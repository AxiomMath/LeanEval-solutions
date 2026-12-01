module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17Primes
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D16
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D9
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D49
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17Via84

/-!
# (13,17): no element of the Monster has order divisible by `13` and `17`

Reduced to `cent17_not_dvd_13`: `13 ∤ |C(y)|` for `y` of order 17 (in fact `C(y) ≅ 17 × L₃(2)`,
of order `17 · 168`), proved in `Cent17Via84.lean` from `84 ∣ |C(y)|` and the block theorem.

Main results:
* `cent17_not_dvd_13`: for `y : Gmat` of order `17`, `13 ∤ |C(y)|`.
* `h13_17_Gmat`: no element of `Gmat` (the Monster) has order divisible by both `13` and `17`.

Route: if `13 ∣ ord g` and `17 ∣ ord g`, then `y = g^(ord g/17)` has order `17` and
`z = g^(ord g/13)` has order `13` and commutes with `y`; so `13 ∣ |C(y)|`, contradicting
`cent17_not_dvd_13`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)


/-- the centraliser of an element of order 17 of the Monster has order prime to 13
(`C(17A) = 17 × L₃(2)`); see `cent17_not_dvd_13_of_84`. -/
theorem cent17_not_dvd_13 (y : Gmat) (hy : orderOf y = 17) :
    ¬ 13 ∣ Nat.card (Subgroup.centralizer ({y} : Set Gmat)) :=
  cent17_not_dvd_13_of_84 y hy

/-- **(13,17)**: no element of `Gmat` has order divisible by both `13` and `17`.
Proof: powers `y`, `z` of `g` of orders `17`, `13` commute, so `z` lies in `C(y)`, whose order
is prime to `13` by `cent17_not_dvd_13`. -/
theorem h13_17_Gmat : ∀ g : Gmat, 13 ∣ orderOf g → 17 ∣ orderOf g → False := by
  intro g h13 h17
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set y := g ^ (orderOf g / 17)
  set z := g ^ (orderOf g / 13)
  have hy : orderOf y = 17 := orderOf_pow_orderOf_div (orderOf_pos g).ne' h17
  have hz : orderOf z = 13 := orderOf_pow_orderOf_div (orderOf_pos g).ne' h13
  have hzC : z ∈ Subgroup.centralizer ({y} : Set Gmat) :=
    Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl g).pow_pow _ _).symm.eq
  apply cent17_not_dvd_13 y hy
  have := orderOf_dvd_natCard (⟨z, hzC⟩ : Subgroup.centralizer ({y} : Set Gmat))
  rw [← hz]
  simpa [Subgroup.orderOf_mk] using this

end CFSG.LeanEval.Ore.M.BigPair
