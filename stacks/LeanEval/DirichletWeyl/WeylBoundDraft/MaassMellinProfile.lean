module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MaassMellinProfile

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

/-- The normalization converting weight-zero inversion to a weight-one FE pair. -/
@[expose] noncomputable def profile (F : ℝ → ℂ) (Q : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ)^(-1/2 : ℂ) * F (x/Q)

lemma continuousOn {F : ℝ → ℂ} (hF : ContinuousOn F (Ioi 0)) {Q : ℝ} (hQ : 0 < Q) :
    ContinuousOn (profile F Q) (Ioi 0) := by
  apply ContinuousOn.mul
  · exact Complex.continuous_ofReal.continuousOn.cpow_const
      (fun x hx => Complex.ofReal_mem_slitPlane.mpr hx)
  · exact hF.comp (continuous_id.div_const Q).continuousOn (fun x hx => div_pos hx hQ)

lemma rapid {F : ℝ → ℂ} (hF : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    {Q : ℝ} (hQ : 0 < Q) (r : ℝ) : profile F Q =O[atTop] (fun x : ℝ => x^r) := by
  obtain ⟨C,hC,h⟩ := (hF (r+1/2)).exists_pos
  have htop : Tendsto (fun x : ℝ => x/Q) atTop atTop := tendsto_id.atTop_div_const hQ
  apply IsBigO.of_bound (C * Q^(-(r+1/2)))
  filter_upwards [htop.eventually h.bound, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [profile, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  norm_num only [div_ofNat_re, neg_re, one_re] at *
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hx' : ‖F (x/Q)‖ ≤ C*(x/Q)^(r+1/2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_pos hx0 hQ).le _)] using hx
  calc
    _ ≤ x^(-(1/2) : ℝ) * (C*(x/Q)^(r+1/2)) :=
      mul_le_mul_of_nonneg_left hx' (Real.rpow_nonneg hx0.le _)
    _ = _ := by
      rw [Real.div_rpow hx0.le hQ.le, Real.rpow_neg hQ.le]
      have hp : x^(-(1/2) : ℝ)*x^(r+1/2) = x^r := by
        rw [← Real.rpow_add hx0]
        congr 1; ring
      linear_combination C*(Q^(r+1/2))⁻¹*hp

lemma inversion {F : ℝ → ℂ} {Q : ℝ} (hQ : 0 < Q) {ε : ℂ}
    (hF : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) {x : ℝ} (hx : 0 < x) :
    profile F Q (1/x) = (ε * (x : ℂ))*profile F Q x := by
  rw [profile, profile]
  have harg : 1/x/Q=1/(Q^2*(x/Q)) := by field_simp
  rw [harg, hF (x/Q) (div_pos hx hQ)]
  have hp : ((1/x : ℝ) : ℂ)^(-1/2 : ℂ) = (x : ℂ)*(x : ℂ)^(-1/2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.inv_cpow_ofReal_nonneg hx.le,
      ← Complex.cpow_neg]
    nth_rw 2 [← Complex.cpow_one (x : ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
    congr 1; ring
  rw [hp]
  ring

/-- The genuine FE pair built from positive-axis continuity, rapid decay and inversion. -/
@[expose] noncomputable def pair (F : ℝ → ℂ) {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) : WeakFEPair ℂ where
  f := profile F Q
  g := profile F Q
  k := 1
  ε := ε
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn hc hQ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn hc hQ).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := hε
  h_feq := by intro x hx; simpa only [Real.rpow_one, smul_eq_mul] using inversion hQ hi hx
  hf_top := by intro r; simpa only [sub_zero] using rapid hd hQ r
  hg_top := by intro r; simpa only [sub_zero] using rapid hd hQ r

lemma strong (F : ℝ → ℂ) {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) :
    IsStrongFEPair (pair F hQ ε hε hc hd hi) := ⟨rfl,rfl⟩

lemma rapid_of_exp {F : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : F =O[atTop] (fun x : ℝ => Real.exp (-c*x))) (r : ℝ) :
    F =O[atTop] (fun x : ℝ => x^r) :=
  hF.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO

end DirichletWeylBound.MaassMellinProfile
