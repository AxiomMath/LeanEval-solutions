module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Parabolic
public import LeanEval.Ore.Lie.POmegaMinus.Bridge

/-!
# Link: `CommModScalar` ⇒ the `StatedProj` statement of the node
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open

/-- Commutators modulo `Z` in `H` give all commutators of `H ⧸ Z`. -/
theorem commutatorSet_quot_of_modScalar {Γ : Type*} [Group Γ] (H Z : Subgroup Γ)
    [(Z.subgroupOf H).Normal]
    (h : ∀ g ∈ H, g ∉ Z → ∃ z ∈ Z, ∃ x ∈ H, ∃ y ∈ H, x * y * x⁻¹ * y⁻¹ = g * z) :
    commutatorSet (H ⧸ Z.subgroupOf H) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  by_cases hgZ : (g : Γ) ∈ Z
  · have : (QuotientGroup.mk g : H ⧸ Z.subgroupOf H) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgZ
    rw [this]; exact ⟨1, 1, by simp [commutatorElement_def]⟩
  obtain ⟨z, hz, x, hx, y, hy, e⟩ := h g g.2 hgZ
  let X : H := ⟨x, hx⟩
  let Y : H := ⟨y, hy⟩
  refine ⟨(QuotientGroup.mk X : H ⧸ Z.subgroupOf H), (QuotientGroup.mk Y : H ⧸ Z.subgroupOf H), ?_⟩
  have hxy : ((X * Y * X⁻¹ * Y⁻¹ : H) : Γ) = g * z := by
    rw [← e]; rfl
  have : (QuotientGroup.mk (X * Y * X⁻¹ * Y⁻¹) : H ⧸ Z.subgroupOf H) = QuotientGroup.mk g := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h2 : (((X * Y * X⁻¹ * Y⁻¹)⁻¹ * g : H) : Γ) = z⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hxy]; group
    rw [h2]; exact Z.inv_mem hz
  rw [← this]
  simp [commutatorElement_def]

theorem proj_of_commModScalar (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] (b c : K)
    (h : CommModScalar (n - 1) K b c) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ := by
  refine commutatorSet_quot_of_modScalar _ _ ?_
  intro g hg hgZ
  exact h g hg hgZ

end CFSG.LeanEval.Ore.OmegaMinus
