module

public import LeanEval.Ore.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# B5B: the case `25 ∣ o(g)` of `hodd5B`

If the group has no element of order 50, every `g` with `25 ∣ o(g)` and `o(g)` even is vacuously a
commutator.  (`B` has no element of order 50; this is the one fact still needed, see `NoOrderFifty`.)
-/

public section

namespace CFSG.LeanEval.Ore.B5B

/-- A group with no element of order 50. -/
@[expose] def NoOrderFifty (G : Type*) [Group G] : Prop := ∀ g : G, orderOf g ≠ 50

/-- An element of order divisible by `25` and `2` yields an element of order `50`. -/
theorem exists_order_fifty {G : Type*} [Group G] {g : G} (h25 : 25 ∣ orderOf g)
    (h2 : 2 ∣ orderOf g) (hpos : orderOf g ≠ 0) : ∃ y : G, orderOf y = 50 := by
  have h50 : 50 ∣ orderOf g := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 25 2) h25 h2
    simpa using this
  exact ⟨g ^ (orderOf g / 50), orderOf_pow_orderOf_div hpos h50⟩

/-- Case `b ≥ 2` of `hodd5B`: vacuous when there are no elements of order 50. -/
theorem hodd5B_b2 {G : Type*} [Group G] [Finite G] (hno : NoOrderFifty G) (zFive : G)
    (P : G → Prop) :
    ∀ g ∈ Subgroup.centralizer ({zFive} : Set G), zFive ∈ Subgroup.zpowers g →
      25 ∣ orderOf g → orderOf g % 2 = 0 → P g → g ∈ commutatorSet G := by
  intro g _ _ h25 h2 _
  exfalso
  obtain ⟨y, hy⟩ := exists_order_fifty h25 (Nat.dvd_of_mod_eq_zero h2) (orderOf_pos g).ne'
  exact hno y hy

end CFSG.LeanEval.Ore.B5B
