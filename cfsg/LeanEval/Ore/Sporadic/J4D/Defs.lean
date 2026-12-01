module

public import LeanEval.Ore.Sporadic.J4D.Gen
public import LeanEval.Ore.Sporadic.J4.P.P23
public import CFSG.Sporadic.J4

/-!
# J4: the 2-local subgroup `H₂ = Hj = 2^11:M24`

`|Hj| = 501397585920 = 2^21 · 3^3 · 5 · 7 · 11 · 23` has the full 2-part `2^21` of `|J4|`
(`J4Facts.cardHj`, `J4Facts.cardJ`), so `Hj` contains a Sylow 2-subgroup (`hsyl`).
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4

/-- the 2-local subgroup -/
noncomputable abbrev H2 : Subgroup J := Hj

theorem card_J' : Nat.card J = 86775571046077562880 := j4Facts.cardJ

theorem card_H2 : Nat.card H2 = 501397585920 := j4Facts.cardHj

theorem hsyl : ∃ P : Sylow 2 J, (P : Subgroup J) ≤ H2 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  refine exists_sylow_le_of_factorization H2 ?_
  have h1 : (501397585920 : ℕ) = 2 ^ 21 * 239085 := by norm_num
  have h2 : (86775571046077562880 : ℕ) = 2 ^ 21 * 41377816699065 := by norm_num
  rw [card_H2, card_J', h1, h2, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num),
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

end CFSG.LeanEval.Ore.J4D
