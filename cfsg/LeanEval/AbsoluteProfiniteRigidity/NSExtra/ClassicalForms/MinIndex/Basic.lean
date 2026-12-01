module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs

/-!
# The order of a simple group is bounded by the factorial of its minimal index

Node R2. A finite simple group `G` acts faithfully on the cosets of a maximal subgroup `M`
(the kernel is a normal subgroup contained in `M ≠ G`, hence trivial), so `G` embeds in
`Sym(G/M)` and `|G| ≤ |G : M|!`. In particular `minMaxIndex G → ∞` as `|G| → ∞`.
-/

@[expose] public section

namespace RandomGeneration

universe u

/-- In a finite nontrivial group the minimal index of a maximal subgroup is attained. -/
theorem exists_isCoatom_index_eq_minMaxIndex (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = minMaxIndex G := by
  obtain ⟨M₀, hM₀, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  have hne : ((fun M : Subgroup G => M.index) '' {M | IsCoatom M}).Nonempty :=
    ⟨_, M₀, hM₀, rfl⟩
  obtain ⟨M, hM, h⟩ := Nat.sInf_mem hne
  exact ⟨M, hM, h⟩

/-- **Node R2**: a finite simple group has order at most `(minMaxIndex G)!`. -/
theorem card_le_factorial_minMaxIndex (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] :
    Nat.card G ≤ (minMaxIndex G).factorial := by
  obtain ⟨M, hM, hidx⟩ := exists_isCoatom_index_eq_minMaxIndex G
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ M)) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases (MonoidHom.normal_ker (MulAction.toPermHom G (G ⧸ M))).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hM.1
      rw [eq_top_iff]
      intro g _
      have : g ∈ (MulAction.toPermHom G (G ⧸ M)).ker := by rw [h]; trivial
      have h2 : g • ((1 : G) : G ⧸ M) = ((1 : G) : G ⧸ M) := by
        simpa using congrArg (fun f => f ((1 : G) : G ⧸ M)) ((MonoidHom.mem_ker).1 this)
      change ((g * 1 : G) : G ⧸ M) = ((1:G) : G ⧸ M) at h2
      rw [mul_one, QuotientGroup.eq] at h2
      simpa using h2
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_perm] at this
  rw [← hidx]
  simpa [Subgroup.index] using this

/-- A finite nontrivial group has a maximal subgroup, and every maximal subgroup has index at
least `2`; so `2 ≤ minMaxIndex G`. -/
theorem two_le_minMaxIndex (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    2 ≤ minMaxIndex G := by
  obtain ⟨M, hM, hidx⟩ := exists_isCoatom_index_eq_minMaxIndex G
  rw [← hidx]
  have := Subgroup.one_lt_index_of_ne_top hM.1
  omega

end RandomGeneration
