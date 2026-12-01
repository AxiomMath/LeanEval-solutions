module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledGraphProjection
public import Mathlib.Analysis.InnerProductSpace.Positive

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScaledGraphResolvent
open ClosedGradientGraph ScaledGraphProjection Complex
open scoped ComplexConjugate
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
variable (G : ClosedSubmodule ℂ (ProductSpace H K)) (a : ℝ) (ha : a ≠ 0)

/-- Variational uniqueness in the genuine closed graph. -/
theorem solution_unique (f : H) (u : G)
    (hu : ∀ v : G, (a : ℂ)^2 * inner ℂ (first v.val) (first u.val) +
      inner ℂ (second v.val) (second u.val) = inner ℂ (first v.val) f) :
    u = solution G a ha f := by
  have h (v : G) : inner ℂ (scale a ha v.val) (scale a ha u.val) =
      inner ℂ (scale a ha v.val) (scale a ha (solution G a ha f).val) := by
    rw [inner_scale, inner_scale]
    exact (hu v).trans (variational G a ha f v).symm
  have hh := h (u - solution G a ha f)
  change inner ℂ (scale a ha (u.val - (solution G a ha f).val)) (scale a ha u.val) =
    inner ℂ (scale a ha (u.val - (solution G a ha f).val))
      (scale a ha (solution G a ha f).val) at hh
  simp only [map_sub] at hh
  have hz : scale a ha u.val - scale a ha (solution G a ha f).val = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right, hh, sub_self]
  exact Subtype.ext ((scale a ha).injective (sub_eq_zero.mp hz))

/-- The exact positive quadratic identity, before discarding the gradient term. -/
theorem quadratic (f : H) :
    inner ℂ (resolvent G a ha f) f =
      ((a^2 * ‖resolvent G a ha f‖^2 + ‖second (solution G a ha f).val‖^2 : ℝ) : ℂ) := by
  have h := variational G a ha f (solution G a ha f)
  change (a : ℂ)^2 * inner ℂ (resolvent G a ha f) (resolvent G a ha f) +
    inner ℂ (second (solution G a ha f).val) (second (solution G a ha f).val) = _ at h
  simpa only [inner_self_eq_norm_sq_to_K, ofReal_add, ofReal_mul, ofReal_pow] using! h.symm

theorem norm_apply_le (f : H) : ‖resolvent G a ha f‖ ≤ (a^2)⁻¹ * ‖f‖ := by
  have h := re_inner_le_norm (𝕜 := ℂ) (resolvent G a ha f) f
  change re (inner ℂ (resolvent G a ha f) f) ≤ _ at h
  rw [quadratic, ofReal_re] at h
  have ha2 : 0 < a^2 := sq_pos_of_ne_zero ha
  by_cases hz : ‖resolvent G a ha f‖ = 0
  · rw [hz]; exact mul_nonneg (inv_nonneg.mpr (sq_nonneg a)) (norm_nonneg f)
  have hp : 0 < ‖resolvent G a ha f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hb : ‖resolvent G a ha f‖ * a^2 ≤ ‖f‖ := by
    nlinarith [sq_nonneg ‖second (solution G a ha f).val‖]
  simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ ha2).mpr hb

theorem norm_le : ‖resolvent G a ha‖ ≤ (a^2)⁻¹ := by
  exact (resolvent G a ha).opNorm_le_bound (inv_nonneg.mpr (sq_nonneg a)) (norm_apply_le G a ha)

/-- Selfadjoint symmetry of the bounded L² resolvent. -/
theorem symmetric (f g : H) :
    inner ℂ (resolvent G a ha f) g = inner ℂ f (resolvent G a ha g) := by
  have h1 := variational G a ha f (solution G a ha g)
  have h2 := variational G a ha g (solution G a ha f)
  have hc := congrArg conj h1
  simp only [map_add, map_mul, map_pow, conj_ofReal, inner_conj_symm] at hc
  exact h2.symm.trans hc

theorem selfAdjoint : IsSelfAdjoint (resolvent G a ha) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric G a ha)

theorem positive : (resolvent G a ha).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨symmetric G a ha, fun f => ?_⟩
  change 0 ≤ re (inner ℂ (resolvent G a ha f) f)
  rw [quadratic, ofReal_re]
  exact add_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg _)) (sq_nonneg _)

/-- The resolvent has zero kernel whenever the original form domain is dense in value space. -/
theorem injective (hD : DenseRange (fun u : G => first u.val)) :
    Function.Injective (resolvent G a ha) := by
  apply (resolvent G a ha).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro f hf
  change resolvent G a ha f = 0 at hf
  have hq := quadratic G a ha f
  rw [hf, inner_zero_left, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_add] at hq
  have hs : second (solution G a ha f).val = 0 := by
    have h := congrArg re hq
    simp only [zero_re, ofReal_re] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (second (solution G a ha f).val)])
  have ho (u : G) : inner ℂ (first u.val) f = 0 := by
    have h := variational G a ha f u
    simpa only [hf, hs, inner_zero_right, mul_zero, add_zero] using h.symm
  have hall : (fun x : H => inner ℂ x f) = fun _ => 0 :=
    hD.equalizer (continuous_id.inner continuous_const) continuous_const (funext ho)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun hall f)

end DirichletWeylBound.ScaledGraphResolvent
