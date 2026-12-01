module

public import LeanEval.Ore.Sporadic.Fi24D.Words

/-!
# Good3A: per-class 2B data for the Fi24′ classes (`BLUEPRINT-Good3A.md`)

For a class `i` of `J = Fi24′` (numbering `Fi24D.rep`, CTblLib `F3+` order, 0-based; `rep 2` is 2b):
* `P2BAt i`: the involution `rep i ^ (ordT i / 2)` has 504 fixed points on the 306936 points, hence
  (`Fi24D.isConj_rep2_of_fix`) is a 2b-involution;
* `C2BAt i`: some conjugate of `rep 2` commutes with `rep i`.
Either way `rep i` commutes with a 2b-involution, whose lift to `M` is 2B: the category of
`BLUEPRINT-Good3A.md` (P2B: 45 classes, C2B: 50 classes).
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

/-- the classes whose half-order power is a 2b-involution -/
@[expose] def p2bL : List (Fin 108) := [2, 8, 10, 13, 15, 16, 19, 20, 21, 22, 25, 26, 27, 35, 37, 38, 39, 41, 42, 44, 45, 46, 47, 49, 52, 56, 58, 60, 62, 64, 65, 67, 75, 76, 77, 78, 79, 80, 81, 90, 94, 95, 96, 103, 104]

/-- the remaining classes commuting with a 2b-involution -/
@[expose] def c2bL : List (Fin 108) := [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 18, 24, 28, 30, 32, 33, 34, 40, 43, 48, 55, 59, 63, 66, 70, 71]

/-- the half-order power of `rep i` has 504 fixed points (it is 2b) -/
@[expose] def P2BAt (i : Fin 108) : Prop :=
  Nat.card {x : Fin 306936 // rep i ^ (ordT i / 2) • x = x} = 504

/-- a conjugate of the 2b-representative `rep 2` commutes with `rep i` -/
@[expose] def C2BAt (i : Fin 108) : Prop :=
  ∃ c : J, Commute (c * rep 2 * c⁻¹) (rep i)

end CFSG.LeanEval.Ore.M.Good3AData
