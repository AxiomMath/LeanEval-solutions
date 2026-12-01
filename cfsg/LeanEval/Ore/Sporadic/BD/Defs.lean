module

public import CFSG.Monster.B.CTIB.Defs
public import CFSG.Monster.B.Final.Max2Nodes
public import LeanEval.Ore.Sporadic.B.Primes.Invol
public import Mathlib.GroupTheory.Sylow

/-!
# Baby Monster: the 2-local subgroup `H₂` of the priority covering lemma

`H₂ = KB = ⟨cB, dB⟩ ≤ B`, the native image of `Jbar = 2^{1+22}.Co2 = C(2B)` (corpus
`Final/Max2Nodes.lean`, `pinned_B_max2_full_native_centralizer_and_two_part`): `|KB| = 354883595661213696000`
`= 2^41 · 161382375`, so `KB` contains a Sylow 2-subgroup of `B` (`hsyl`).
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.Monster.B CFSG.Monster.B.CTIB

/-- the 2-local subgroup `H₂` -/
noncomputable abbrev H2 : Subgroup B := CFSG.Monster.B.KB

theorem card_H2 : Nat.card H2 = 354883595661213696000 :=
  (pinned_B_max2_full_native_centralizer_and_two_part CTIB.betaS_explicit iotaS iotaS_beta).2.1

/-- The subgroup `H2` of `B` contains a Sylow 2-subgroup of `B`. -/
theorem hsyl : ∃ P : Sylow 2 B, (P : Subgroup B) ≤ H2 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  haveI : Finite H2 := inferInstance
  obtain ⟨Q⟩ := Sylow.nonempty (G := H2) (p := 2)
  have hv2 : (354883595661213696000 : ℕ).factorization 2 = 41 := by
    have : (354883595661213696000 : ℕ) = 2 ^ 41 * 161382375 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have hQ : Nat.card Q = 2 ^ 41 := by
    rw [Sylow.card_eq_multiplicity, card_H2, hv2]
  have hQ' : IsPGroup 2 (Q.map H2.subtype) := (Q.isPGroup').map _
  obtain ⟨P, hP⟩ := hQ'.exists_le_sylow
  have hPc : Nat.card P = 2 ^ 41 := by
    rw [Sylow.card_eq_multiplicity, card_B]
    have : (2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 : ℕ) =
        2 ^ 41 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by ring
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have hc : Nat.card (Q.map H2.subtype) = 2 ^ 41 := by
    rw [Subgroup.card_map_of_injective H2.subtype_injective, hQ]
  have heq : Q.map H2.subtype = (P : Subgroup B) :=
    Subgroup.eq_of_le_of_card_ge hP (by rw [hc]; exact hPc.le)
  exact ⟨P, by rw [← heq]; exact Subgroup.map_subtype_le _⟩

end CFSG.LeanEval.Ore.BD
