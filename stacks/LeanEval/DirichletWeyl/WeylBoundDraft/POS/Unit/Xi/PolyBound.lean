module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.DeltaMvecU
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDecay
public import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ: polynomial (indeed bounded) growth of `Ξ` and its `v`-derivative (S4a-leaf `xi_polyBound`)

* `hasDerivAt_planarCoeff`: differentiation under the `u`-integral for `v ↦ ∫₀¹ e(−μu) P(u, v) du`;
* `norm_planarCoeff_le`: the trivial bound for the coefficient.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Metric UpperHalfPlane
open TernaryThetaCosetTranslation (e)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e_mul (μ : ℝ) : Continuous fun u : ℝ => e (-μ * u) := by
  unfold e; fun_prop

/-- Bound for a `u`-Fourier coefficient on `[0,1]`. -/
lemma norm_planarCoeff_le (μ : ℝ) (Q : ℝ → ℂ) {B : ℝ} (hB : ∀ u, ‖Q u‖ ≤ B) :
    ‖∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Q u‖ ≤ B := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := B)
    (f := fun u => e (-μ * u) * Q u) (by simp) (fun u _ => by rw [norm_mul, norm_e, one_mul]; exact hB u)
  simpa using this

/-- Differentiation under the `u`-integral of a planar function. -/
theorem hasDerivAt_planarCoeff (μ : ℝ) (P P' : ℝ → ℝ → ℂ) (B : ℝ)
    (hP : ∀ x y, 0 < y → HasDerivAt (P x) (P' x y) y)
    (hPc : ∀ y, 0 < y → Continuous fun x => P x y)
    (hP'c : ∀ y, 0 < y → Continuous fun x => P' x y)
    (hB' : ∀ x y, 1 / 2 ≤ y → ‖P' x y‖ ≤ B)
    {v : ℝ} (hv : 1 / 2 < v) :
    HasDerivAt (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * P u v)
      (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * P' u v) v := by
  have hv0 : 0 < v := by linarith
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun v u => e (-μ * u) * P u v) (F' := fun v u => e (-μ * u) * P' u v) (x₀ := v)
    (bound := fun _ => B) (s := ball v (v - 1 / 2)) (ball_mem_nhds v (by linarith)) ?_ ?_ ?_ ?_ (integrable_const B) ?_
  · exact this.2
  · filter_upwards [Ioi_mem_nhds hv0] with x hx
    exact ((continuous_e_mul μ).mul (hPc x hx)).aestronglyMeasurable
  · exact ((continuous_e_mul μ).mul (hPc v hv0)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact ((continuous_e_mul μ).mul (hP'c v hv0)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u x hx => ?_
    rw [norm_mul, norm_e, one_mul]
    apply hB'
    have := (mem_ball_iff_norm.mp hx)
    rw [Real.norm_eq_abs, abs_lt] at this
    linarith
  · refine Filter.Eventually.of_forall fun u x hx => ?_
    have := (mem_ball_iff_norm.mp hx)
    rw [Real.norm_eq_abs, abs_lt] at this
    exact (hP u x (by linarith)).const_mul _

/-! ### Planar jets: functions on `ℍ` with a bounded `y`-derivative -/

/-- `G : ℍ → ℂ` has a *planar jet*: on `y > 0`, `G(x+iy) = P x y` with `P` differentiable in `y` (derivative `P'`),
`P, P'` continuous in `x`, and `P, P'` bounded on `y ≥ 1/2`. -/
def PlanarJet (G : ℍ → ℂ) : Prop :=
  ∃ (P P' : ℝ → ℝ → ℂ) (B : ℝ),
    (∀ x y, ∀ h : 0 < y, G (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) = P x y) ∧
    (∀ x y, 0 < y → HasDerivAt (P x) (P' x y) y) ∧
    (∀ y, 0 < y → Continuous fun x => P x y) ∧
    (∀ y, 0 < y → Continuous fun x => P' x y) ∧
    (∀ x y, 1 / 2 ≤ y → ‖P x y‖ ≤ B ∧ ‖P' x y‖ ≤ B)

lemma PlanarJet.zero : PlanarJet (fun _ : ℍ => (0 : ℂ)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, 0, fun _ _ _ => rfl, fun _ _ _ => hasDerivAt_const _ _,
    fun _ _ => continuous_const, fun _ _ => continuous_const, fun _ _ _ => by simp⟩

lemma PlanarJet.add {G H : ℍ → ℂ} (hG : PlanarJet G) (hH : PlanarJet H) :
    PlanarJet (fun τ => G τ + H τ) := by
  obtain ⟨P, P', B, e1, d1, c1, c1', b1⟩ := hG
  obtain ⟨Q, Q', C, e2, d2, c2, c2', b2⟩ := hH
  refine ⟨fun x y => P x y + Q x y, fun x y => P' x y + Q' x y, B + C, fun x y h => by
    simp only [e1 x y h, e2 x y h], fun x y h => (d1 x y h).add (d2 x y h),
    fun y h => (c1 y h).add (c2 y h), fun y h => (c1' y h).add (c2' y h), fun x y hy => ?_⟩
  exact ⟨(norm_add_le _ _).trans (add_le_add (b1 x y hy).1 (b2 x y hy).1),
    (norm_add_le _ _).trans (add_le_add (b1 x y hy).2 (b2 x y hy).2)⟩

lemma PlanarJet.const_mul (c : ℂ) {G : ℍ → ℂ} (hG : PlanarJet G) : PlanarJet (fun τ => c * G τ) := by
  obtain ⟨P, P', B, e1, d1, c1, c1', b1⟩ := hG
  refine ⟨fun x y => c * P x y, fun x y => c * P' x y, ‖c‖ * B, fun x y h => by
    simp only [e1 x y h], fun x y h => (d1 x y h).const_mul c,
    fun y h => continuous_const.mul (c1 y h), fun y h => continuous_const.mul (c1' y h), fun x y hy => ?_⟩
  exact ⟨by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b1 x y hy).1 (norm_nonneg _),
    by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b1 x y hy).2 (norm_nonneg _)⟩

lemma PlanarJet.sum {ι : Type*} (t : Finset ι) (G : ι → ℍ → ℂ) (h : ∀ i ∈ t, PlanarJet (G i)) :
    PlanarJet (fun τ => ∑ i ∈ t, G i τ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PlanarJet.zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Lift

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineProjectedRegularity
  TernaryThetaDomainPairing

variable {q : ℕ} [NeZero q]

lemma sqrt_le_two_mul {y : ℝ} (hy : 1 / 2 ≤ y) : Real.sqrt y ≤ 2 * y :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- The even Shintani lift components have a planar jet (from the jet-decay bounds of the ported lift). -/
theorem planarJet_shintaniVec {F : ℍ → ℂ} (hF : POS.RegularRep q F) (s : VecIndex q) :
    PlanarJet (shintaniVec (q := q) false F s) := by
  have hJ := liftJet_derivatives false (q * q) F hF.continuous hF.decay s
  have hB := fun j k n => TernaryThetaAffineProjectedJetDecay.bound false (q * q) F hF.continuous hF.decay
    hF.integrable hF.mean s (δ := 1 / 2) (by norm_num) j k n
  obtain ⟨C0, hC0, b00⟩ := hB 0 0 1
  obtain ⟨C1, hC1, b01⟩ := hB 0 1 1
  obtain ⟨C2, hC2, b00'⟩ := hB 0 0 0
  have hcont : ∀ j k y, 0 < y → Continuous fun x : ℝ => liftJet false (q * q) F s j k (x, y) :=
    fun j k y hy => continuous_iff_continuousAt.2 fun x =>
      ((hJ j k (x, y) hy).continuousAt).comp (f := fun x : ℝ => (x, y))
        (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun x y => (Real.sqrt y : ℂ) * liftJet false (q * q) F s 0 0 (x, y),
    fun x y => SqrtProductDifferential.first y * liftJet false (q * q) F s 0 0 (x, y) +
      (Real.sqrt y : ℂ) * liftJet false (q * q) F s 0 1 (x, y), 2 * C0 + C2 + 2 * C1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h]
    exact even_lift_eq (q * q) F hF.continuous hF.decay s ⟨(⟨x, y⟩ : ℂ), h⟩
  · intro x y hy
    exact SqrtProductDifferential.derivative_product hy
      (TernaryThetaCosetTauDifferential.has_y (liftJet false (q * q) F s) hJ 0 0 x y hy)
  · intro y hy
    exact continuous_const.mul (hcont 0 0 y hy)
  · intro y hy
    exact (continuous_const.mul (hcont 0 0 y hy)).add (continuous_const.mul (hcont 0 1 y hy))
  · intro x y hy
    have hy0 : 0 < y := by linarith
    have h00 := b00 (x, y) hy
    have h01 := b01 (x, y) hy
    have h00' := b00' (x, y) hy
    simp only [pow_one, pow_zero, one_mul] at h00 h01 h00'
    have hs := sqrt_le_two_mul hy
    have hsn : ‖(Real.sqrt y : ℂ)‖ = Real.sqrt y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hfirst : ‖SqrtProductDifferential.first y‖ ≤ 1 := by
      rw [SqrtProductDifferential.first, norm_div, hsn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le,
        Complex.norm_ofNat]
      exact (div_le_one (by positivity)).2 hs
    have e0 : ‖liftJet false (q * q) F s 0 0 (x, y)‖ ≤ C2 := h00'
    have e1 : Real.sqrt y * ‖liftJet false (q * q) F s 0 0 (x, y)‖ ≤ 2 * C0 := by
      calc _ ≤ (2 * y) * ‖liftJet false (q * q) F s 0 0 (x, y)‖ := by gcongr
        _ ≤ 2 * C0 := by nlinarith
    have e2 : Real.sqrt y * ‖liftJet false (q * q) F s 0 1 (x, y)‖ ≤ 2 * C1 := by
      calc _ ≤ (2 * y) * ‖liftJet false (q * q) F s 0 1 (x, y)‖ := by gcongr
        _ ≤ 2 * C1 := by nlinarith
    constructor
    · rw [norm_mul, hsn]; linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hsn]
      have : ‖SqrtProductDifferential.first y‖ * ‖liftJet false (q * q) F s 0 0 (x, y)‖ ≤ 1 * C2 :=
        mul_le_mul hfirst e0 (norm_nonneg _) zero_le_one
      linarith

/-- The projected lift components have planar jets. -/
theorem planarJet_shintaniVecU {F : ℍ → ℂ} (hF : POS.RegularRep q F) (r : VecIndex q) :
    PlanarJet (shintaniVecU (q := q) false F r) := by
  have : shintaniVecU (q := q) false F r = fun τ =>
      ∑ s, projectU (q * q) (Pi.single s 1) r * shintaniVec (q := q) false F s τ :=
    funext (shintaniVecU_eq_sum false F r)
  rw [this]
  exact PlanarJet.sum _ _ fun s _ => (planarJet_shintaniVec hF s).const_mul _

end Lift

/-- The `u`-coefficient of a planar-jet function, rescaled by `a ≥ 1`, is differentiable in `v ≥ 1`, bounded,
with derivative bounded by `a B`. -/
theorem planarJet_uCoeff {G : ℍ → ℂ} (hG : PlanarJet G) (μ a : ℝ) (ha : 1 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ, 1 ≤ v →
      DifferentiableAt ℝ (fun v => uCoeff μ G (a * v)) v ∧ ‖uCoeff μ G (a * v)‖ ≤ B ∧
        ‖deriv (fun v => uCoeff μ G (a * v)) v‖ ≤ a * B := by
  obtain ⟨P, P', B, e1, d1, c1, c1', b1⟩ := hG
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (b1 0 (1 / 2) le_rfl).1
  have hu : ∀ w, 0 < w → uCoeff μ G w = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * P u w := by
    intro w hw
    unfold uCoeff
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp only [e1 u w hw])
  refine ⟨B, hB0, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have hav : 1 / 2 < a * v := by nlinarith
  have hD := hasDerivAt_planarCoeff μ P P' B d1 c1 c1' (fun x y hy => (b1 x y hy).2) hav
  have hm : HasDerivAt (fun v : ℝ => a * v) a v := by simpa using (hasDerivAt_id v).const_mul a
  have hc := hD.scomp v hm
  have hev : (fun v => uCoeff μ G (a * v)) =ᶠ[nhds v]
      ((fun w => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * P u w) ∘ fun v => a * v) := by
    filter_upwards [Ioi_mem_nhds hv0] with t ht
    exact hu _ (by simp only [mem_Ioi] at ht; nlinarith)
  have hc' := hc.congr_of_eventuallyEq hev
  refine ⟨hc'.differentiableAt, ?_, ?_⟩
  · rw [hu _ (by linarith)]
    exact norm_planarCoeff_le μ (fun u => P u (a * v)) fun u => (b1 u _ hav.le).1
  · rw [hc'.deriv, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (norm_planarCoeff_le μ (fun u => P' u (a * v)) fun u => (b1 u _ hav.le).2) (by linarith)

section XiBound

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates

variable {q : ℕ} [NeZero q]

/-- **`Ξ` and its `v`-derivative are bounded on `[1, ∞)`** (for the even parity). -/
theorem xi_bounded {F : ℍ → ℂ} (hF : POS.IsRegTest q F) :
    ∃ C : ℝ, ∀ v : ℝ, 1 ≤ v →
      ‖Xi (q * q) false (shintaniVecU false F) v‖ ≤ C ∧
      ‖deriv (fun v => Xi (q * q) false (shintaniVecU false F) v) v‖ ≤ C := by
  classical
  have key : ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)), ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ, 1 ≤ v →
      DifferentiableAt ℝ (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j))
        ((n : ℝ) ^ 2 * v)) v ∧
      ‖uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j)) ((n : ℝ) ^ 2 * v)‖ ≤ B ∧
      ‖deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j))
        ((n : ℝ) ^ 2 * v)) v‖ ≤ (n : ℝ) ^ 2 * B := by
    intro n hn j
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_mem_divisors hn
    exact planarJet_uCoeff (planarJet_shintaniVecU hF.2 _) _ _ (by nlinarith)
  choose! B hB0 hB using key
  refine ⟨∑ n ∈ (4 * (q * q)).divisors, ∑ j : ZMod (period (q * q)),
    |(n : ℝ) ^ (xiExp false)| * (1 + (n : ℝ) ^ 2) * B n j, fun v hv => ?_⟩
  have hn1 : ∀ n ∈ (4 * (q * q)).divisors, (1 : ℝ) ≤ n := fun n hn => by
    exact_mod_cast Nat.pos_of_mem_divisors hn
  constructor
  · unfold Xi
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hin : ‖∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j)) ((n : ℝ) ^ 2 * v)‖ ≤
        ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_e, one_mul]
        have := (hB n hn j v hv).2.1
        nlinarith [hB0 n hn j, sq_nonneg (n : ℝ)])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |(n : ℝ) ^ (xiExp false)| * ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg _)
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  · have hd : HasDerivAt (fun v => Xi (q * q) false (shintaniVecU false F) v)
        (∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp false) : ℝ) : ℂ) *
          ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
            deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j))
              ((n : ℝ) ^ 2 * v)) v) v := by
      unfold Xi
      refine HasDerivAt.fun_sum fun n hn => (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
      exact ((hB n hn j v hv).1.hasDerivAt).const_mul _
    rw [hd.deriv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hin : ‖∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU false F (firstFamily (q * q) n j))
          ((n : ℝ) ^ 2 * v)) v‖ ≤
        ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_e, one_mul]
        have := (hB n hn j v hv).2.2
        nlinarith [hB0 n hn j, sq_nonneg (n : ℝ)])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |(n : ℝ) ^ (xiExp false)| * ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg _)
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end XiBound

end DirichletWeylBound.POS.Unit.Xi
