module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortDyadicPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortCompleteSumBound
open Complex CompleteCharacterSum ShortDyadicPoisson
open scoped FourierTransform

lemma norm_completeSum_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod (q*r)) : ‖completeSum χ m₁ m₂ m₃‖ ≤ ((q*r : ℕ) : ℝ) := by
  have hc : (0:ℝ) < (q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hu : Fintype.card (ZMod (q*r))ˣ ≤ q*r := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (fun y : (ZMod (q*r))ˣ => (y : ZMod (q*r))) Units.val_injective
  have hs : ∀ y : (ZMod (q*r))ˣ, ∀ x₁ x₂ x₃ : ZMod (q*r),
      ‖χ (toModulus q r x₁)*starRingEnd ℂ (χ (toModulus q r (x₂*x₃)))*
        χ (toModulus q r (y : ZMod (q*r)))^2*
        ZMod.stdAddChar (m₁*x₁+m₂*x₂+m₃*x₃+x₁*(y : ZMod (q*r))+x₂*x₃*(↑(y⁻¹) : ZMod (q*r)))‖ ≤ 1 := by
    intro y x₁ x₂ x₃
    simp only [norm_mul,norm_pow,Complex.norm_conj,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
    exact mul_le_one₀ (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
      (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _))
  unfold completeSum
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (((q*r : ℕ) : ℝ)^3)⁻¹ * ∑ _y : (ZMod (q*r))ˣ, ∑ _x₁ : ZMod (q*r),
        ∑ _x₂ : ZMod (q*r), ∑ _x₃ : ZMod (q*r), (1:ℝ) := by
      gcongr
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro y _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro x₁ _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro x₂ _
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun x₃ _ => hs y x₁ x₂ x₃)
    _ = (Fintype.card (ZMod (q*r))ˣ : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
      field_simp
      <;> ring
    _ ≤ _ := by exact_mod_cast hu

lemma norm_dualCoefficient_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (m : HOctantPoisson.Frequency) : ‖dualCoefficient (r := r) χ b m‖ ≤ ((q*r : ℕ) : ℝ) := by
  cases b
  · exact norm_completeSum_le χ _ _ _
  · change ‖χ (-1)*completeSum χ _ _ _‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (norm_completeSum_le χ _ _ _)

lemma norm_term_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) (m : HOctantPoisson.Frequency) :
    ‖term (r := r) χ T Δ d n b m‖ ≤
      ‖𝓕 (ShortDyadicWeight.weight χ T Δ d ((q*r : ℕ) : ℝ) n b)
        (MultidimensionalPoisson.latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖ := by
  have hc : (0:ℝ) < (q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  rw [term,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_right (norm_dualCoefficient_le χ b m) (norm_nonneg _)).trans_eq (mul_comm _ _)

end DirichletWeylBound.ShortCompleteSumBound
