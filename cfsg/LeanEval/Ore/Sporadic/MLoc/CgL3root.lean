module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import LeanEval.Ore.Sporadic.MLoc.CgL3rootDefs
public import LeanEval.Ore.Sporadic.M3B.L3B.Excl3
public import LeanEval.Ore.Sporadic.M3B.L3B.H3BKlein
public import LeanEval.Ore.Sporadic.MLoc.No3C.Main

/-!
# `CgL3root` from the 3-class theorem and "no 3C in `Cgen`"

* `X3root'`: every order-3 element of `M` is `3A`, `3C` or `3B` (spike 709c3334 / dbec1ebe:
  `x3root_of h3B_holds`, branch s-M-3Bres, `M3B/L3B/Excl3`).
* `No3CinCgen`: no order-3 element of `C(tGmat)` is a `3C` element (named input; every even-order
  M-class with 3-part `3C` has a `2B` involution power, CTblLib).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence

/-- `X3root'` is proved: `x3root_of h3B_holds` (s-M-3Bres, spike 709c3334 / dbec1ebe). -/
theorem x3root'_holds : X3root' := x3root_of h3B_holds

theorem cgL3root_of (hX : X3root') (h3C : No3CinCgen) : CgL3root := by
  intro y hy ho
  rcases hX y ho with h | h | h
  · exact Or.inl h
  · exact absurd h (h3C y hy ho)
  · exact Or.inr h

theorem cgL3root_final : CgL3root := cgL3root_of x3root'_holds no3CinCgen

end CFSG.LeanEval.Ore.M
