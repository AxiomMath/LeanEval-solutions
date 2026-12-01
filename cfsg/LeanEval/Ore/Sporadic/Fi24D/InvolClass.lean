module

public import LeanEval.Ore.Sporadic.Fi24D.Export
public import LeanEval.Ore.Sporadic.Fi24D.Orders
public import LeanEval.Ore.Sporadic.Fi24D.NonConj

/-!
# Fi24-D: involution classes `2a`, `2b` detected by fixed-point counts

An involution of `J = Fi24'` with `3512` (resp. `504`) fixed points on the `306936` cosets is
conjugate to `rep 1` (`2a`) (resp. `rep 2` (`2b`)).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Conjugate elements of `J` have the same number of fixed points on the `306936` points. -/
theorem fix_eq_of_isConj {g h : J} (hc : IsConj g h) :
    Nat.card {x : Fin 306936 // g • x = x} = Nat.card {x : Fin 306936 // h • x = x} := by
  by_contra hne
  exact nonconj_of_fix_ne hne hc

/-- Every involution of `J` is conjugate to `rep 1` or `rep 2`. -/
theorem exists_rep_involution (w : J) (hw : orderOf w = 2) :
    ∃ i : Fin 108, IsConj (rep i) w ∧ (i = 1 ∨ i = 2) := by
  obtain ⟨i, hi⟩ := rep_cover_isConj w
  refine ⟨i, hi, ?_⟩
  have h2 : ordT i = 2 := by rw [← rep_orderOf, orderOf_eq_of_isConj_aux hi, hw]
  have : ∀ j : Fin 108, ordT j = 2 → j = 1 ∨ j = 2 := by decide +kernel
  exact this i h2

/-- An involution with `504` fixed points is conjugate to `rep 2` (class `2b`). -/
theorem isConj_rep2_of_fix (w : J) (hw : orderOf w = 2)
    (hfix : Nat.card {x : Fin 306936 // w • x = x} = 504) : IsConj (rep 2) w := by
  obtain ⟨i, hi, h12⟩ := exists_rep_involution w hw
  rcases h12 with rfl | rfl
  · have := (fixc 1).symm.trans ((fix_eq_of_isConj hi).trans hfix)
    exact absurd this (by decide +kernel)
  · exact hi

/-- An involution with `3512` fixed points is conjugate to `rep 1` (class `2a`). -/
theorem isConj_rep1_of_fix (w : J) (hw : orderOf w = 2)
    (hfix : Nat.card {x : Fin 306936 // w • x = x} = 3512) : IsConj (rep 1) w := by
  obtain ⟨i, hi, h12⟩ := exists_rep_involution w hw
  rcases h12 with rfl | rfl
  · exact hi
  · have := (fixc 2).symm.trans ((fix_eq_of_isConj hi).trans hfix)
    exact absurd this (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24D
