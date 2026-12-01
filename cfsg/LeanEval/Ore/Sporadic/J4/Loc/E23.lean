module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Fix
public import LeanEval.Ore.Sporadic.Local.Cyclic
public import LeanEval.Ore.Sporadic.J4.Loc.NoInv

/-!
# `|C_J(x23)| = 23`

From `|C| ≤ 69` (fixed points of `x23` on `Ω`, `E23Fix`), `23 ∥ |J|`, Sylow's count
(`sylow_normalizer_arith`: `|C|·e·i = |J|`, `e ∣ 22`, `i ≡ 1 mod 23`) and the corpus lemma
`no_inv_commute` (no involution commutes with an element of order 23).
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Count
  CFSG.LeanEval.Ore.Cyclic

theorem J4_card_centralizer_x23 : Nat.card (Subgroup.centralizer ({x23} : Set J)) = 23 := by
  have hp : (23 : ℕ).Prime := by norm_num
  have hJ : Nat.card J = 86775571046077562880 := CFSG.Sporadic.J4.card_J CFSG.Sporadic.J4.j4Facts
  have : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hnd : ¬ 23 ^ 2 ∣ Nat.card J := by rw [hJ]; norm_num
  obtain ⟨e, i, he, -, hcard, hi⟩ := sylow_normalizer_arith hp orderOf_x23 hnd (x := x23) (k := 1)
    (by simp)
  set n := Nat.card (Subgroup.centralizer ({x23} : Set J)) with hn
  have h23 : 23 ∣ n := orderOf_x23 ▸ orderOf_dvd_card_centralizer_of_commute (Commute.refl x23)
  have hle : n ≤ 69 := card_centralizer_x23_le
  have hpos : 0 < n := Nat.card_pos
  have hno2 : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨u, hu, hc⟩ := exists_prime_commute_of_dvd x23 Nat.prime_two h2
    exact no_inv_commute'
      CFSG.Sporadic.J4.j4Facts orderOf_x23 (by norm_num) (by norm_num) u hu hc.eq
  have he' : e ∈ Nat.divisors 22 := Nat.mem_divisors.2 ⟨by simpa using he, by norm_num⟩
  have hn' : n = 23 ∨ n = 46 ∨ n = 69 := by omega
  rw [hJ] at hcard
  have hedivs : e = 1 ∨ e = 2 ∨ e = 11 ∨ e = 22 := by
    have : e ∣ 22 := by simpa using he
    have h22 : Nat.divisors 22 = {1, 2, 11, 22} := by decide
    rw [h22] at he'
    simpa using he'
  rcases hn' with h | h | h
  · exact h
  · exact absurd (h ▸ (by norm_num : 2 ∣ 46)) hno2
  · exfalso
    rcases hedivs with rfl | rfl | rfl | rfl <;> rw [h] at hcard <;> omega

end CFSG.LeanEval.Ore.J4Loc
