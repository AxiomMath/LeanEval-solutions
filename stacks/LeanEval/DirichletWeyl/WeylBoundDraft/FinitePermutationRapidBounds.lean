module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationProjector
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FinitePermutationRapidBounds
open scoped BigOperators
variable {R P : Type*} [Fintype R]

lemma weighted_bound (H : Subgroup (Equiv.Perm R)) (F : R → P → ℂ) (w : P → ℝ) (s : Set P)
    (hw : ∀ p ∈ s, 0 ≤ w p)
    (h : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ s, w p * ‖F r p‖ ≤ C) (r : R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ s, w p * ‖FinitePermutationProjector.project H (fun t => F t p) r‖ ≤ C := by
  choose B hB hb using h
  refine ⟨‖(Fintype.card H : ℂ)⁻¹‖ * ∑ g : H, B (g.val r),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hB (g.val r))),?_⟩
  intro p hp
  rw [FinitePermutationProjector.project,norm_mul,mul_left_comm (w p)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ w p * ∑ g : H, ‖F (g.val r) p‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw p hp)
    _ = ∑ g : H, w p * ‖F (g.val r) p‖ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun g _ => hb (g.val r) p hp)

end DirichletWeylBound.FinitePermutationRapidBounds
