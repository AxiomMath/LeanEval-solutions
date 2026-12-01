module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKFourierDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.BesselKSpatialJets

open Complex

/-- Actual first argument derivative, expressed in adjacent orders. -/
def K1 (ν : ℂ) (x : ℝ) : ℂ := -(BesselK.K (ν+1) x+BesselK.K (ν-1) x)/2

/-- Actual second argument derivative, expressed in orders shifted by two. -/
def K2 (ν : ℂ) (x : ℝ) : ℂ :=
  (BesselK.K (ν+2) x+2*BesselK.K ν x+BesselK.K (ν-2) x)/4

theorem hasDerivAt_K (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (BesselK.K ν) (K1 ν x) x := BesselK.hasDerivAt_K_x ν hx

theorem hasDerivAt_K1 (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K1 ν) (K2 ν x) x := by
  have h := ((BesselK.hasDerivAt_K_x (ν+1) hx).add
    (BesselK.hasDerivAt_K_x (ν-1) hx)).neg.div_const 2
  refine (show HasDerivAt (K1 ν) _ x from h).congr_deriv ?_
  simp only [K2,show ν+1+1=ν+2 by ring,add_sub_cancel_right,
    sub_add_cancel,show ν-1-1=ν-2 by ring]
  ring

/-- The modified Bessel differential equation follows from the proved order recurrences. -/
theorem bessel_equation (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ)^2*K2 ν x+(x : ℂ)*K1 ν x = ((x : ℂ)^2+ν^2)*BesselK.K ν x := by
  have h0 := BesselK.K_order_recurrence ν hx
  have hp := BesselK.K_order_recurrence (ν+1) hx
  have hm := BesselK.K_order_recurrence (ν-1) hx
  simp only [show ν+1+1=ν+2 by ring,add_sub_cancel_right] at hp
  simp only [sub_add_cancel,show ν-1-1=ν-2 by ring] at hm
  unfold K1 K2
  linear_combination (x : ℂ)/4*hp-(x : ℂ)/4*hm+ν/2*h0

/-- A positive real power and its first two formal derivatives. -/
def heightPower (r : ℂ) (y : ℝ) : ℂ := (y : ℂ)^r

theorem hasDerivAt_heightPower (r : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightPower r) (r*heightPower (r-1) y) y := by
  change HasDerivAt (fun u : ℝ => (u : ℂ)^r) (r*(y : ℂ)^(r-1)) y
  by_cases hr : r = 0
  · subst r
    simpa [heightPower] using (hasDerivAt_const y (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hy.ne' hr

theorem continuousOn_heightPower (r : ℂ) : ContinuousOn (heightPower r) (Set.Ioi 0) :=
  fun _y hy => (hasDerivAt_heightPower r hy).continuousAt.continuousWithinAt

/-- The radial Fourier-Bessel profile with its literal square-root normalization. -/
def radial (ν : ℂ) (a y : ℝ) : ℂ := heightPower (1/2) y*BesselK.K ν (a*y)

def radial1 (ν : ℂ) (a y : ℝ) : ℂ :=
  (1/2 : ℂ)*heightPower (-1/2) y*BesselK.K ν (a*y)+
    (a : ℂ)*heightPower (1/2) y*K1 ν (a*y)

def radial2 (ν : ℂ) (a y : ℝ) : ℂ :=
  (-1/4 : ℂ)*heightPower (-3/2) y*BesselK.K ν (a*y)+
    (a : ℂ)*heightPower (-1/2) y*K1 ν (a*y)+
      (a : ℂ)^2*heightPower (1/2) y*K2 ν (a*y)

theorem radial_eq (ν : ℂ) (a : ℝ) {y : ℝ} (hy : 0 < y) :
    radial ν a y = (Real.sqrt y : ℂ)*BesselK.K ν (a*y) := by
  unfold radial heightPower
  congr 1
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hy.le]
  norm_num

theorem hasDerivAt_radial (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (radial ν a) (radial1 ν a y) y := by
  have hK := (hasDerivAt_K ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have h := (hasDerivAt_heightPower (1/2) hy).mul hK
  refine (show HasDerivAt (radial ν a) _ y from h).congr_deriv ?_
  simp only [Function.comp_apply,real_smul,radial1,show (1/2 : ℂ)-1 = -1/2 by norm_num]
  ring_nf

theorem hasDerivAt_radial1 (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (radial1 ν a) (radial2 ν a y) y := by
  have hK := (hasDerivAt_K ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hK1 := (hasDerivAt_K1 ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have h := (((hasDerivAt_heightPower (-1/2) hy).const_mul (1/2 : ℂ)).mul hK).add
    (((hasDerivAt_heightPower (1/2) hy).const_mul (a : ℂ)).mul hK1)
  refine (show HasDerivAt (radial1 ν a) _ y from h).congr_deriv ?_
  simp only [Function.comp_apply,real_smul,radial2,show (-1/2 : ℂ)-1 = -3/2 by norm_num,
    show (1/2 : ℂ)-1 = -1/2 by norm_num]
  ring_nf

/-- Multiplication by the positive height shifts a real exponent without a branch ambiguity. -/
theorem height_mul_power (r : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ)*heightPower r y = heightPower (r+1) y := by
  unfold heightPower
  rw [Complex.cpow_add _ _ (by exact_mod_cast hy.ne'),Complex.cpow_one,mul_comm]

/-- The radial profile solves the exact separated hyperbolic eigenfunction equation. -/
theorem radial_equation (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (y : ℂ)^2*(radial2 ν a y-(a : ℂ)^2*radial ν a y) =
      (ν^2-1/4)*radial ν a y := by
  have h1 : (y : ℂ)*heightPower (-3/2) y = heightPower (-1/2) y := by
    simpa only [show (-3/2 : ℂ)+1 = -1/2 by norm_num] using height_mul_power (-3/2) hy
  have h2 : (y : ℂ)*heightPower (-1/2) y = heightPower (1/2) y := by
    simpa only [show (-1/2 : ℂ)+1 = 1/2 by norm_num] using height_mul_power (-1/2) hy
  have hB := bessel_equation ν (mul_pos ha hy)
  rw [Complex.ofReal_mul] at hB
  unfold radial radial2
  linear_combination (heightPower (1/2) y)*hB-
    (y : ℂ)*BesselK.K ν (a*y)/4*h1-
    BesselK.K ν (a*y)/4*h2+(y : ℂ)*(a : ℂ)*K1 ν (a*y)*h2

end DirichletWeylBound.BesselKSpatialJets
