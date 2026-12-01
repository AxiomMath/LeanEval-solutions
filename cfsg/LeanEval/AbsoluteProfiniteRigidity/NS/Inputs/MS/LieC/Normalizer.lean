module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Defs

/-!
# Maximal supplements of the socle: normalisers of invariant subgroups

`A` finite with simple non-abelian socle `S` (`RelComm.IsASSocle`).  A subgroup `X ≤ S` with
`1 < X < S` is not normal in `A`; so a maximal subgroup `M` normalising it equals `N_A(X)`.  This is
the basic counting device of `BLUEPRINT-MSLie.md`: `M ↦ X` is injective on the members of
`Fam S t` that normalise a given `X`.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm

universe u

variable {A : Type u} [Group A] [Finite A] {S : Subgroup A}

/-- A subgroup `1 < X < S` of the socle has a proper normaliser, so a maximal subgroup
normalising `X` is `N_A(X)`.  Proof: if `N_A(X) = ⊤` then `X.subgroupOf S` is normal in the simple
group `S`. -/
theorem eq_normalizer_of_le (hS : IsASSocle S) {M X : Subgroup A} (hM : IsCoatom M)
    (hX : X ≤ S) (hX1 : X ≠ ⊥) (hXS : X ≠ S) (hMX : M ≤ Subgroup.normalizer (X : Set A)) :
    M = Subgroup.normalizer (X : Set A) := by
  rcases eq_or_lt_of_le hMX with h | h
  · exact h
  · exfalso
    have htop := hM.2 _ h
    have hN : X.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    haveI : IsSimpleGroup S := hS.2.1
    haveI : (X.subgroupOf S).Normal := hN.subgroupOf S
    have hnn := this
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (X.subgroupOf S) with h1 | h1
    · apply hX1
      rw [Subgroup.subgroupOf_eq_bot] at h1
      exact h1.eq_bot_of_le hX
    · apply hXS
      rw [Subgroup.subgroupOf_eq_top] at h1
      exact le_antisymm hX h1

/-- **Generation count.**  The members of `Fam S t` normalising some `X = ⟨x₁,…,x_c⟩ ≤ S` with
`1 < X < S` number at most `|S| ^ c` (`M = N_A(X)` by `eq_normalizer_of_le`; `X` is determined by
`x : Fin c → S`). -/
theorem card_fam_gen_le (hS : IsASSocle S) (c t : ℕ) :
    Nat.card {M : Subgroup A // M ∈ Fam S t ∧ ∃ x : Fin c → A, (∀ i, x i ∈ S) ∧
      Subgroup.closure (Set.range x) ≠ ⊥ ∧ Subgroup.closure (Set.range x) ≠ S ∧
      M ≤ Subgroup.normalizer (Subgroup.closure (Set.range x) : Set A)} ≤ Nat.card S ^ c := by
  classical
  let F : (Fin c → S) → Subgroup A := fun x =>
    Subgroup.normalizer (Subgroup.closure (Set.range (fun i => (x i : A))) : Set A)
  have hmem : ∀ M : {M : Subgroup A // M ∈ Fam S t ∧ ∃ x : Fin c → A, (∀ i, x i ∈ S) ∧
      Subgroup.closure (Set.range x) ≠ ⊥ ∧ Subgroup.closure (Set.range x) ≠ S ∧
      M ≤ Subgroup.normalizer (Subgroup.closure (Set.range x) : Set A)}, M.1 ∈ Set.range F := by
    rintro ⟨M, hMF, x, hx, h1, h2, h3⟩
    have hle : Subgroup.closure (Set.range x) ≤ S := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hx i
    have := eq_normalizer_of_le hS hMF.1 hle h1 h2 h3
    exact ⟨fun i => ⟨x i, hx i⟩, this.symm⟩
  let g := fun M => (⟨M.1, hmem M⟩ : Set.range F)
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext (by simpa [g] using h)
  calc Nat.card _ ≤ Nat.card (Set.range F) := Nat.card_le_card_of_injective g hg
    _ ≤ Nat.card (Fin c → S) :=
      Nat.card_le_card_of_surjective (Set.rangeFactorization F) Set.rangeFactorization_surjective
    _ = Nat.card S ^ c := by simp [Nat.card_fun]

end NikolovSegal.MS.LieC
