module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2InteriorWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GL2LargeMellinTail

lemma exists_inverse_GammaReal_strip : ∃ K : ℝ, 0 < K ∧
    ∀ x t : ℝ, (1/4 : ℝ) ≤ x → x ≤ 2 →
      ‖(Gammaℝ ((x : ℂ)+I*t))⁻¹‖ ≤ K*Real.exp (10*|t|) := by
  have hcont : Continuous (fun x : ℝ => (Gammaℝ (x : ℂ))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.continuous.comp continuous_ofReal
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (1/4 : ℝ) 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro x t hx hx'
  have hx0 : 0 < x := by linarith
  have hn : ‖Gammaℝ (x : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Gammaℝ_ne_zero_of_re_pos (by simpa using hx0))
  have hnt : 0 < ‖Gammaℝ ((x : ℂ)+I*t)‖ := norm_pos_iff.mpr
    (Gammaℝ_ne_zero_of_re_pos (by simpa using hx0))
  have hv := GL2InteriorGamma.GammaReal_vertical_shift (x0 := 1/4) (by norm_num) hx t (-t)
  norm_num only [add_neg_cancel, Complex.ofReal_zero, mul_zero, add_zero, abs_neg] at hv
  have hq : ‖Gammaℝ (x : ℂ)‖/‖Gammaℝ ((x : ℂ)+I*t)‖ ≤ Real.exp (10*|t|) :=
    (div_le_iff₀ hnt).mpr hv
  have hb : ‖(Gammaℝ (x : ℂ))⁻¹‖ ≤ |B|+1 :=
    (hB x ⟨hx,hx'⟩).trans (by linarith [le_abs_self B])
  rw [norm_inv] at hb ⊢
  calc
    _ = ‖Gammaℝ (x : ℂ)‖⁻¹ * (‖Gammaℝ (x : ℂ)‖/‖Gammaℝ ((x : ℂ)+I*t)‖) := by field_simp
    _ ≤ ‖Gammaℝ (x : ℂ)‖⁻¹ * Real.exp (10*|t|) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ (|B|+1)*Real.exp (10*|t|) := mul_le_mul_of_nonneg_right hb (by positivity)

lemma exists_reciprocalGammaFactor_strip : ∃ K : ℝ, 0 < K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x t : ℝ), (1/4 : ℝ) ≤ x → x ≤ 1 →
      ‖GL2ComplexWeight.reciprocalGammaFactor χ ((x : ℂ)+I*t)‖ ≤ K*Real.exp (10*|t|) := by
  obtain ⟨K,hK,hb⟩ := exists_inverse_GammaReal_strip
  refine ⟨K,hK,?_⟩
  intro q χ x t hx hx'
  rw [GL2ComplexWeight.reciprocalGammaFactor, GL2InteriorWeight.gammaFactor_base]
  exact hb (GL2InteriorWeight.parityPoint χ x) t
    (hx.trans (GL2InteriorWeight.parityPoint_bounds χ x).1)
    (by linarith [(GL2InteriorWeight.parityPoint_bounds χ x).2])

lemma point_re_narrow {z : ℂ} (hz : |z.im| ≤ 1/8) :
    (1/4 : ℝ) ≤ (GL2ComplexWeight.point z).re ∧ (GL2ComplexWeight.point z).re ≤ 1 := by
  have h := abs_le.mp hz
  simp only [GL2ComplexWeight.point, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im,
    zero_mul, one_mul, zero_sub]
  constructor <;> linarith

lemma exists_inversePair_narrow : ∃ K : ℝ, 0 < K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), |z.im| ≤ 1/8 →
      ‖GL2ComplexWeight.inversePair χ z‖ ≤ K*Real.exp (20*|z.re|) := by
  obtain ⟨K,hK,hb⟩ := exists_reciprocalGammaFactor_strip
  refine ⟨K^2,by positivity,?_⟩
  intro q χ z hz
  have hp := hb χ (GL2ComplexWeight.point z).re z.re (point_re_narrow hz).1 (point_re_narrow hz).2
  have hneg : |(-z).im| ≤ 1/8 := by simpa using hz
  have hn := hb χ (GL2ComplexWeight.point (-z)).re (-z).re (point_re_narrow hneg).1 (point_re_narrow hneg).2
  rw [← GL2InteriorWeight.point_eq_re] at hp hn
  simp only [neg_re,abs_neg] at hn
  rw [GL2ComplexWeight.inversePair,norm_mul]
  calc
    _ ≤ (K*Real.exp (10*|z.re|))*(K*Real.exp (10*|z.re|)) := mul_le_mul hp hn (norm_nonneg _) (by positivity)
    _ = K^2*Real.exp (20*|z.re|) := by rw [show 20*|z.re| = 10*|z.re|+10*|z.re| by ring,Real.exp_add]; ring

end DirichletWeylBound.GL2LargeMellinTail
