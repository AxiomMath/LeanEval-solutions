module

public import LeanEval.Ore.Sporadic.Local.Cyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Ly: `C(z) = ⟨z⟩` for `z` of order 31, 37, 67 (abstract, `|G| = |Ly|`)

No normaliser witness is needed (`e0 = 1`, `x = 1`). Exclusions: 2, 3, 5 (`hsmall`); 7, 11, 31, 37
from 67 (`h67`), 11 from 37 (`h37`) (fixed spaces on `F₅^111`, `CyclicLyModel`). Order: 67 (no
other prime at all), 37 (support `{7, 31, 37}`), 31 (support `{7, 11, 31}`).
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup

/-- `|Ly| = 2^8·3^7·5^6·7·11·31·37·67`. -/
abbrev nLy : ℕ := 51765179004000000

theorem prime_dvd_nLy {q : ℕ} (hq : q.Prime) (h : q ∣ nLy) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 31 ∨ q = 37 ∨ q = 67 := by
  have h' : q ∣ 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67 := h
  simp only [hq.dvd_mul] at h'
  rcases h' with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1
      (hq.dvd_of_dvd_pow h))))
  all_goals first
    | exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))))))

theorem ly_big_centralizers {G : Type*} [Group G] [Finite G] (hG : Nat.card G = nLy)
    (hsmall : ∀ u z : G, (orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 67) →
      (orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5) → ¬ Commute u z)
    (h67 : ∀ u z : G, orderOf z = 67 →
      (orderOf u = 7 ∨ orderOf u = 11 ∨ orderOf u = 31 ∨ orderOf u = 37) → ¬ Commute u z)
    (h37 : ∀ u z : G, orderOf z = 37 → orderOf u = 11 → ¬ Commute u z) :
    ∀ u : G, (orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 67) →
      Nat.card (centralizer ({u} : Set G)) = orderOf u := by
  have hpr : ∀ v : G, (orderOf v).Prime → orderOf v = 2 ∨ orderOf v = 3 ∨ orderOf v = 5 ∨
      orderOf v = 7 ∨ orderOf v = 11 ∨ orderOf v = 31 ∨ orderOf v = 37 ∨ orderOf v = 67 :=
    fun v hv => prime_dvd_nLy hv (hG ▸ orderOf_dvd_natCard v)
  have c67 : ∀ u : G, orderOf u = 67 → Nat.card (centralizer ({u} : Set G)) = 67 := by
    intro u hu
    refine card_centralizer_eq_of_no_commute (by norm_num) hu (by rw [hG]; decide +kernel) ?_
    intro v hv hne hc
    rcases hpr v hv with e | e | e | e | e | e | e | e
    · exact hsmall v u (Or.inr (Or.inr hu)) (Or.inl e) hc
    · exact hsmall v u (Or.inr (Or.inr hu)) (Or.inr (Or.inl e)) hc
    · exact hsmall v u (Or.inr (Or.inr hu)) (Or.inr (Or.inr e)) hc
    · exact h67 v u hu (Or.inl e) hc
    · exact h67 v u hu (Or.inr (Or.inl e)) hc
    · exact h67 v u hu (Or.inr (Or.inr (Or.inl e))) hc
    · exact h67 v u hu (Or.inr (Or.inr (Or.inr e))) hc
    · exact hne e
  have c37 : ∀ u : G, orderOf u = 37 → Nat.card (centralizer ({u} : Set G)) = 37 := by
    intro u hu
    refine card_centralizer_eq_of_arith (by norm_num) hu hG (by decide +kernel)
      (x := 1) (k := 1) (by group) (one_dvd _) [(37, 1), (7, 1), (31, 1)]
      (by intro qa h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro v hv hc
    rcases hpr v hv with e | e | e | e | e | e | e | e
    · exact absurd hc (hsmall v u (Or.inr (Or.inl hu)) (Or.inl e))
    · exact absurd hc (hsmall v u (Or.inr (Or.inl hu)) (Or.inr (Or.inl e)))
    · exact absurd hc (hsmall v u (Or.inr (Or.inl hu)) (Or.inr (Or.inr e)))
    · rw [e]; decide +kernel
    · exact absurd hc (h37 v u hu e)
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · exact absurd hc.symm (h67 u v e (Or.inr (Or.inr (Or.inr hu))))
  have c31 : ∀ u : G, orderOf u = 31 → Nat.card (centralizer ({u} : Set G)) = 31 := by
    intro u hu
    refine card_centralizer_eq_of_arith (by norm_num) hu hG (by decide +kernel)
      (x := 1) (k := 1) (by group) (one_dvd _) [(31, 1), (7, 1), (11, 1)]
      (by intro qa h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro v hv hc
    rcases hpr v hv with e | e | e | e | e | e | e | e
    · exact absurd hc (hsmall v u (Or.inl hu) (Or.inl e))
    · exact absurd hc (hsmall v u (Or.inl hu) (Or.inr (Or.inl e)))
    · exact absurd hc (hsmall v u (Or.inl hu) (Or.inr (Or.inr e)))
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · rw [e]; decide +kernel
    · have hd := orderOf_dvd_card_centralizer_of_commute hc
      rw [c37 v e, hu] at hd
      norm_num at hd
    · exact absurd hc.symm (h67 u v e (Or.inr (Or.inr (Or.inl hu))))
  intro u hu
  rcases hu with e | e | e <;> rw [e]
  · exact c31 u e
  · exact c37 u e
  · exact c67 u e

end CFSG.LeanEval.Ore.Cyclic
