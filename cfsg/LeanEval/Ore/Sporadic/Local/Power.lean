module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Centralisers of powers

`C(g) ≤ C(g^k)`, hence a centraliser-order bound for all elements of order `d` bounds `C(g)` for every
`g` whose order is a multiple of `d` (`card_centralizer_le_of_orderOf`).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- The centraliser of an element lies in the centraliser of each of its powers. -/
theorem centralizer_singleton_le_pow (g : G) (k : ℕ) :
    Subgroup.centralizer ({g} : Set G) ≤ Subgroup.centralizer ({g ^ k} : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  exact (Commute.pow_right hx k).eq

/-- `|C(g)| ≤ |C(g ^ k)|`. -/
theorem card_centralizer_le_pow [Finite G] (g : G) (k : ℕ) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) ≤
      Nat.card (Subgroup.centralizer ({g ^ k} : Set G)) :=
  Subgroup.card_le_of_le (centralizer_singleton_le_pow g k)

/-- If `g` has order `n` and `d ∣ n`, `g ^ (n / d)` has order `d`; so a bound for centralisers of
elements of order `d` bounds `C(g)`. -/
theorem card_centralizer_le_of_orderOf [Finite G] {g : G} {d : ℕ} (hd : d ∣ orderOf g)
    (c : ℕ) (h : ∀ z : G, orderOf z = d → Nat.card (Subgroup.centralizer ({z} : Set G)) ≤ c) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ c := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  refine (card_centralizer_le_pow g (orderOf g / d)).trans (h _ ?_)
  rw [orderOf_pow' _ (Nat.div_pos (Nat.le_of_dvd hpos hd) hdpos).ne', Nat.gcd_eq_right
    (Nat.div_dvd_of_dvd hd)]
  exact Nat.div_div_self hd hpos.ne'

end CFSG.LeanEval.Ore
