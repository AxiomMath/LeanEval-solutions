module

public import CFSG.LieType.Steinberg.CentralExt.PSUMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SUOddClosed
public import CFSG.LieType.Steinberg.CentralExt.SUThreeField
public import CFSG.LieType.Steinberg.CentralExt.SUEvenFieldTwo

/-!
# `δ*`, type U: `SU_n(q)` is centrally closed on the corpus range (node `qs-dstar-typeU-section`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open CFSG.Open

/-- The range of `(n, q)` where the corpus proves that `SU_n(q)` is centrally closed.  The failures with
`n ≥ 3` are `PSU_3(2)`, `PSU_4(2)`, `PSU_4(3)` and `PSU_6(2)`. -/
@[expose] def UGood (n p f : ℕ) : Prop :=
  (Even n ∧ 4 ≤ n ∧ 4 ≤ p ^ f) ∨ (¬ Even n ∧ 3 ≤ n ∧ (n, p ^ f) ≠ (3, 2)) ∨
    (Even n ∧ 6 ≤ n ∧ p = 3 ∧ f = 1) ∨ (Even n ∧ 8 ≤ n ∧ p = 2 ∧ f = 1)

variable {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

theorem statedSU_section (hF : Nat.card F = (p ^ f) ^ 2) {n : ℕ} (hg : UGood n p f)
    {E : Type} [Group E] [Finite E] {π : E →* StatedSU n (p ^ f) F}
    (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E) :
    ∃ s : StatedSU n (p ^ f) F →* E, ∀ g, π (s g) = g := by
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · subst h0
      have h1 : Nat.card F = 1 := by simpa using hF
      haveI := Fintype.ofFinite F
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      rw [Nat.card_eq_fintype_card] at h1
      omega
    · exact h0
  rcases hg with ⟨he, hn, hq⟩ | ⟨ho, hn, hq⟩ | ⟨he, hn, rfl, rfl⟩ | ⟨he, hn, rfl, rfl⟩
  · exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_exists_section_of_central hF he hn
      hq hπ hcen
  · exact CFSG.LieType.Steinberg.CentralExt.SUOdd.statedSU_odd_exists_section_of_central hF hf hn
      ho hq hπ hcen
  · exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_three_exists_section_of_central
      hF he hn hπ hcen
  · haveI : CharP F 2 := ‹CharP F 2›
    exact CFSG.LieType.Steinberg.CentralExt.SUEvenTwo.statedSU_exists_section_of_central_two
      hF he hn hπ hcen

end NikolovSegal.Quasisimple.DStar.TypeU
