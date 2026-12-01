module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinContinuedLaplacian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinStripGreen

open Complex MeasureTheory EisensteinSpatialKernel EisensteinSpatialDerivatives
open scoped Topology ComplexConjugate

/-- Five pure-coordinate jets: f, fx, fy, fxx, fyy. All derivatives are actual derivatives. -/
def IsEigenJet (F : Fin 5 → Plane → ℂ) (ell : ℂ) : Prop :=
  (∀ j, ContinuousOn (F j) upper) ∧ ∀ x y : ℝ, 0 < y →
    HasDerivAt (fun x => F 0 (x,y)) (F 1 (x,y)) x ∧
    HasDerivAt (fun x => F 1 (x,y)) (F 3 (x,y)) x ∧
    HasDerivAt (fun y => F 0 (x,y)) (F 2 (x,y)) y ∧
    HasDerivAt (fun y => F 2 (x,y)) (F 4 (x,y)) y ∧
    -(y : ℂ)^2*(F 3 (x,y)+F 4 (x,y)) = ell*F 0 (x,y) ∧
    Function.Periodic (fun x => F 0 (x,y)) 1

/-- Wronskian orientation corresponding to the negative hyperbolic Laplacian. -/
def W (F G : Fin 5 → Plane → ℂ) (j : Fin 5) (p : Plane) : ℂ :=
  F 0 p*conj (G j p)-F j p*conj (G 0 p)

def stripPair (F G : Fin 5 → Plane → ℂ) (a b : ℝ) : ℂ :=
  ∫ y in a..b, ∫ x in (0 : ℝ)..1, F 0 (x,y)*conj (G 0 (x,y))/(y : ℂ)^2

def boundaryFlux (F G : Fin 5 → Plane → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, W F G 2 (x,y)

theorem continuous_x {f : Plane → ℂ} (hf : ContinuousOn f upper) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => f (x,y)) :=
  hf.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hy)

theorem continuousOn_y {f : Plane → ℂ} (hf : ContinuousOn f upper) {a b : ℝ}
    (ha : 0 < a) (x : ℝ) : ContinuousOn (fun y => f (x,y)) (Set.Icc a b) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ha.trans_le hy.1)

theorem continuousOn_W {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) (j : Fin 5) : ContinuousOn (W F G j) upper :=
  ((hF.1 0).mul (hG.1 j).star).sub ((hF.1 j).mul (hG.1 0).star)

/-- Periodicity of the actual derivative follows by differentiating translation. -/
theorem periodic_dx {F : Fin 5 → Plane → ℂ} {ell : ℂ} (hF : IsEigenJet F ell)
    {y : ℝ} (hy : 0 < y) : Function.Periodic (fun x => F 1 (x,y)) 1 := by
  intro x
  have h := ((hF.2 (x+1) y hy).1).scomp x ((hasDerivAt_id x).add_const 1)
  have hp := (hF.2 x y hy).2.2.2.2.2
  have he : (fun x => F 0 (x+1,y)) = (fun x => F 0 (x,y)) := funext hp
  simp only [Function.comp_def,id_eq,one_smul] at h
  rw [he] at h
  exact h.unique (hF.2 x y hy).1

theorem W_periodic_x {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) {y : ℝ} (hy : 0 < y) :
    W F G 1 (1,y) = W F G 1 (0,y) := by
  have hf := (hF.2 0 y hy).2.2.2.2.2 0
  have hg := (hG.2 0 y hy).2.2.2.2.2 0
  have hfx := periodic_dx hF hy 0
  have hgx := periodic_dx hG hy 0
  simpa only [zero_add,W,hf,hg,hfx,hgx] using
    congrArg₂ (fun (a b : ℂ) => a-b)
      (congrArg₂ (fun a b : ℂ => a*conj b) hf hgx)
      (congrArg₂ (fun a b : ℂ => a*conj b) hfx hg)

/-- Mixed first-order products cancel in the derivative of the Wronskian. -/
theorem hasDerivAt_W {f f₁ f₂ g g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (hf : HasDerivAt f (f₁ x) x) (hf₁ : HasDerivAt f₁ (f₂ x) x)
    (hg : HasDerivAt g (g₁ x) x) (hg₁ : HasDerivAt g₁ (g₂ x) x) :
    HasDerivAt (fun x => f x*conj (g₁ x)-f₁ x*conj (g x))
      (f x*conj (g₂ x)-f₂ x*conj (g x)) x := by
  convert! (hf.mul hg₁.star).sub (hf₁.mul hg.star) using 1
  change f x*star (g₂ x)-f₂ x*star (g x) = _
  ring

theorem hasDerivAt_W_x {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => W F G 1 (x,y)) (W F G 3 (x,y)) x :=
  hasDerivAt_W (f := fun x => F 0 (x,y)) (f₁ := fun x => F 1 (x,y))
    (f₂ := fun x => F 3 (x,y)) (g := fun x => G 0 (x,y))
    (g₁ := fun x => G 1 (x,y)) (g₂ := fun x => G 3 (x,y)) (hF.2 x y hy).1 (hF.2 x y hy).2.1 (hG.2 x y hy).1 (hG.2 x y hy).2.1

theorem hasDerivAt_W_y {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y => W F G 2 (x,y)) (W F G 4 (x,y)) y :=
  hasDerivAt_W (f := fun y => F 0 (x,y)) (f₁ := fun y => F 2 (x,y))
    (f₂ := fun y => F 4 (x,y)) (g := fun y => G 0 (x,y))
    (g₁ := fun y => G 2 (x,y)) (g₂ := fun y => G 4 (x,y)) (hF.2 x y hy).2.2.1 (hF.2 x y hy).2.2.2.1
    (hG.2 x y hy).2.2.1 (hG.2 x y hy).2.2.2.1

theorem divergence_eq {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) (p : Plane) (hp : 0 < p.2) :
    W F G 3 p+W F G 4 p = (ell-conj μ)*(F 0 p*conj (G 0 p)/(p.2 : ℂ)^2) := by
  have hf := (hF.2 p.1 p.2 hp).2.2.2.2.1
  have hg := congrArg conj (hG.2 p.1 p.2 hp).2.2.2.2.1
  simp only [map_mul,map_add,map_neg,map_pow,conj_ofReal] at hg
  have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 hy)).mpr
  unfold W
  linear_combination conj (G 0 p)*hf-F 0 p*hg

/-- The entire horizontal side contribution vanishes by true derivative periodicity. -/
theorem integral_W_x_eq_zero {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, W F G 3 (x,y)) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_W_x hF hG x y hy)
    ((continuous_x (continuousOn_W hF hG 3) hy).intervalIntegrable 0 1),W_periodic_x hF hG hy,sub_self]

/-- Continuous integrands on a finite positive strip admit the exact two interval-integral orders. -/
theorem strip_integral_swap {f : Plane → ℂ} (hf : ContinuousOn f upper)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, ∫ x in (0 : ℝ)..1, f (x,y)) = ∫ x in (0 : ℝ)..1, ∫ y in a..b, f (x,y) := by
  have hi : IntegrableOn f (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc a b) :=
    (hf.mono (fun p hp => ha.trans_le hp.2.1)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  symm
  apply MeasureTheory.integral_integral_swap
  simpa [Measure.prod_restrict,Measure.volume_eq_prod,IntegrableOn,Function.uncurry] using! hi

/-- Exact finite-strip Green identity for actual smooth period-one eigenfunctions. -/
theorem strip_green {F G : Fin 5 → Plane → ℂ} {ell μ : ℂ}
    (hF : IsEigenJet F ell) (hG : IsEigenJet G μ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (ell-conj μ)*stripPair F G a b = boundaryFlux F G b-boundaryFlux F G a := by
  have he : ∀ y∈Set.Icc a b,
      (ell-conj μ)*(∫ x in (0 : ℝ)..1, F 0 (x,y)*conj (G 0 (x,y))/(y : ℂ)^2) =
        ∫ x in (0 : ℝ)..1, W F G 4 (x,y) := by
    intro y hy
    have hy0 := ha.trans_le hy.1
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in (0 : ℝ)..1, W F G 3 (x,y)+W F G 4 (x,y) := by
        apply intervalIntegral.integral_congr
        intro x _
        exact (divergence_eq hF hG (x,y) hy0).symm
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((continuous_x (continuousOn_W hF hG 3) hy0).intervalIntegrable 0 1)
          ((continuous_x (continuousOn_W hF hG 4) hy0).intervalIntegrable 0 1),
          integral_W_x_eq_zero hF hG hy0,zero_add]
  rw [stripPair,← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ y in a..b, ∫ x in (0 : ℝ)..1, W F G 4 (x,y) :=
      intervalIntegral.integral_congr (fun y hy => he y (Set.uIcc_of_le hab ▸ hy))
    _ = ∫ x in (0 : ℝ)..1, ∫ y in a..b, W F G 4 (x,y) :=
      strip_integral_swap (continuousOn_W hF hG 4) ha hab
    _ = ∫ x in (0 : ℝ)..1, W F G 2 (x,b)-W F G 2 (x,a) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hasDerivAt_W_y hF hG x y (ha.trans_le ((Set.uIcc_of_le hab ▸ hy).1)))
        ((continuousOn_y (continuousOn_W hF hG 4) ha x).intervalIntegrable_of_Icc hab)
    _ = _ := intervalIntegral.integral_sub
      ((continuous_x (continuousOn_W hF hG 2) (ha.trans_le hab)).intervalIntegrable 0 1)
      ((continuous_x (continuousOn_W hF hG 2) ha).intervalIntegrable 0 1)

end DirichletWeylBound.EisensteinStripGreen
