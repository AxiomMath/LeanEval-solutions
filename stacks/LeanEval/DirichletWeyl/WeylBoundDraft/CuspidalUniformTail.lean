module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalFormDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalClosedTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalUniformTail
open CuspidalFormDomain CuspHorizontalPoincare
variable {q : ℕ} [NeZero q]

/-- The genuine cusp mass is uniformly controlled by the inherited ORIGINAL graph norm. -/
theorem bound (χ : DirichletCharacter ℂ q) (u : FormDomain χ) {R Y : ℝ}
    (_hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hY : 1 ≤ Y) :
    CuspChartMass.quotientTail (inclusion χ u) Y ≤
      ENNReal.ofReal ((2 * atlasConstant χ) / Y ^ 2 * R ^ 2) := by
  apply (CuspidalClosedTail.tail_bound χ u.val u.property hY).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (mul_nonneg (by norm_num) (atlasConstant_nonneg χ)) (sq_nonneg _))
  have hg := (gradient_norm_le χ u).trans hu
  change ‖gradient χ u‖ ^ 2 ≤ R ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) hg 2

/-- On each bounded original graph set the TRUE quotient cusp tails tend uniformly to zero. -/
theorem uniformly_small (χ : DirichletCharacter ℂ q) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ u : FormDomain χ, ‖u‖ ≤ R →
      CuspChartMass.quotientTail (inclusion χ u) Y < ENNReal.ofReal δ := by
  obtain ⟨Y,hY⟩ := exists_gt (max 1 ((2 * atlasConstant χ) * R ^ 2 / δ))
  have hY1 : 1 ≤ Y := le_of_lt ((le_max_left _ _).trans_lt hY)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hA : (2 * atlasConstant χ) * R ^ 2 < Y * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hY)
  refine ⟨Y,hY1,fun u hu => (bound χ u hR hu hY1).trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
  rw [div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hY0)]
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  nlinarith

/-- The same tail estimate is uniform over every bounded sequence in the original graph space. -/
theorem sequence_uniformly_small (χ : DirichletCharacter ℂ q) (u : ℕ → FormDomain χ)
    {R δ : ℝ} (hR : 0 ≤ R) (hu : ∀ n, ‖u n‖ ≤ R) (hδ : 0 < δ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ n,
      CuspChartMass.quotientTail (inclusion χ (u n)) Y < ENNReal.ofReal δ := by
  obtain ⟨Y,hY,h⟩ := uniformly_small χ hR hδ
  exact ⟨Y,hY,fun n => h (u n) (hu n)⟩

end DirichletWeylBound.CuspidalUniformTail
