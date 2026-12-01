module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalRoots

public noncomputable section
namespace CFSG.LeanEval.Ore.Chev
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Polynomial

theorem f4_no_four_chain (β : Fin Tag.F4.rank → ℤ) (hβ : IsRoot Tag.F4 β) (i : Fin Tag.F4.rank) :
    ¬ (IsRoot Tag.F4 (β + (Pi.single i 1 : Fin Tag.F4.rank → ℤ)) ∧ IsRoot Tag.F4 (β + (2:ℤ) • (Pi.single i 1 : Fin Tag.F4.rank → ℤ)) ∧
      IsRoot Tag.F4 (β + (3:ℤ) • (Pi.single i 1 : Fin Tag.F4.rank → ℤ))) := by
  have key : ∀ β ∈ rootFinset Tag.F4, ∀ i : Fin Tag.F4.rank,
      ¬ (β + (Pi.single i 1 : Fin Tag.F4.rank → ℤ) ∈ rootFinset Tag.F4 ∧ β + (2:ℤ) • (Pi.single i 1 : Fin Tag.F4.rank → ℤ) ∈ rootFinset Tag.F4 ∧
        β + (3:ℤ) • (Pi.single i 1 : Fin Tag.F4.rank → ℤ) ∈ rootFinset Tag.F4) := by
    decide +kernel
  simpa only [mem_rootFinset] using key β (mem_rootFinset.2 hβ) i

theorem string_sum_le_two {τ : Tag} (hτ : τ ≠ Tag.G2) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    {i : Fin τ.rank} (h₁ : α ≠ Pi.single i 1) (h₂ : α ≠ -Pi.single i 1) :
    stringUp τ i α + stringDown τ i α ≤ 2 := by
  by_cases hs : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8
  · have := EvenOddRadical.string_le_one hs hα h₁ h₂
    omega
  · have hF : τ = Tag.F4 := by
      cases τ <;> simp_all
    subst hF
    obtain ⟨h3, hs⟩ := isRoot_add_smul_single_iff hα i h₁ h₂
    by_contra hlt
    have h3' : stringUp Tag.F4 i α + stringDown Tag.F4 i α = 3 := by omega
    apply f4_no_four_chain (α + (-(stringDown Tag.F4 i α : ℤ)) • Pi.single i 1)
      ((hs _).2 ⟨by omega, by omega⟩) i
    refine ⟨?_, ?_, ?_⟩
    · have := (hs (-(stringDown Tag.F4 i α : ℤ) + 1)).2 ⟨by omega, by omega⟩
      convert this using 1; simp [add_smul, add_assoc]
    · have := (hs (-(stringDown Tag.F4 i α : ℤ) + 2)).2 ⟨by omega, by omega⟩
      convert this using 1; simp [add_smul, add_assoc]
    · have := (hs (-(stringDown Tag.F4 i α : ℤ) + 3)).2 ⟨by omega, by omega⟩
      convert this using 1; simp [add_smul, add_assoc]

theorem stringDown_le_of_ne {τ : Tag} {B : ℕ} (hB : (τ ≠ Tag.G2 ∧ B = 2) ∨ B = 3)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) {i : Fin τ.rank}
    (h₁ : α ≠ Pi.single i 1) (h₂ : α ≠ -Pi.single i 1) :
    stringDown τ i α ≤ B ∧ stringUp τ i α ≤ B := by
  rcases hB with ⟨hτ, rfl⟩ | rfl
  · have := string_sum_le_two hτ hα h₁ h₂
    omega
  · have := (isRoot_add_smul_single_iff hα i h₁ h₂).1
    omega

end CFSG.LeanEval.Ore.Chev
