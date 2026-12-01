module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Split
public import LeanEval.Ore.Lie.OmMinus2.Ore8
public import LeanEval.Ore.Lie.OmMinus2.Ore10

/-!
# `Ω⁻_{2m+2}(2)` for `m ∈ {3, 4}`: direct certificates (`PΩ⁻₈(2)`, `PΩ⁻₁₀(2)`; minimal degrees 119, 495)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open in
/-- Commutators in the quotient lift to commutators modulo `Z`. -/
theorem modScalar_of_commutatorSet_quot {Γ : Type*} [Group Γ] (H Z : Subgroup Γ)
    [(Z.subgroupOf H).Normal] (h : commutatorSet (H ⧸ Z.subgroupOf H) = Set.univ) :
    ∀ g ∈ H, g ∉ Z → ∃ z ∈ Z, ∃ x ∈ H, ∃ y ∈ H, x * y * x⁻¹ * y⁻¹ = g * z := by
  intro g hg _
  have hmem : (QuotientGroup.mk (⟨g, hg⟩ : H) : H ⧸ Z.subgroupOf H) ∈ commutatorSet (H ⧸ Z.subgroupOf H) := by
    rw [h]; exact Set.mem_univ _
  obtain ⟨X, Y, hXY⟩ := hmem
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective X
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective Y
  have h1 : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : H ⧸ Z.subgroupOf H) = QuotientGroup.mk ⟨g, hg⟩ := by
    rw [← hXY]; simp [commutatorElement_def]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
  refine ⟨((x * y * x⁻¹ * y⁻¹)⁻¹ * ⟨g, hg⟩ : H)⁻¹, ?_, x, x.2, y, y.2, ?_⟩
  · exact Z.inv_mem h1
  · simp

open CFSG.Open in
theorem commModScalar_three_two (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (h2 : Nat.card K = 2) : CommModScalar 3 K b c :=
  fun g hg hgZ => modScalar_of_commutatorSet_quot _ _
    (OmM2.ore_POmegaMinus_two_four K h2 b c hbc) g hg hgZ

open CFSG.Open in
theorem commModScalar_four_two (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (h2 : Nat.card K = 2) : CommModScalar 4 K b c :=
  fun g hg hgZ => modScalar_of_commutatorSet_quot _ _
    (OmM2.ore_POmegaMinus_two_five K h2 b c hbc) g hg hgZ

/-- `m = 3, 4` from the CertKitOm certificates (`OmMinus2`). -/
theorem ore_omegaMinus_two_cert (m : ℕ) (hm3 : 3 ≤ m) (hm4 : m ≤ 4) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (h2 : Nat.card K = 2) : CommModScalar m K b c := by
  rcases Nat.lt_or_ge m 4 with h | h
  · obtain rfl : m = 3 := by omega
    exact commModScalar_three_two K b c hbc h2
  · obtain rfl : m = 4 := by omega
    exact commModScalar_four_two K b c hbc h2

end CFSG.LeanEval.Ore.OmegaMinus
