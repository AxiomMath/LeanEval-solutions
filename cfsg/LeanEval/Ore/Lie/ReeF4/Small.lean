module

public import CFSG.LieType.Simplicity.ReeLarge
public import LeanEval.Ore.Lie.ReeF4.Gauss.M1Main

/-!
# Ore for `²F₄(8)`

The smallest Ree group of type `F₄` (`m = 1`, `|K| = 8`) is the exceptional case of the Ellers–Gordeev
Gauss-decomposition route (the split torus has no regular element), so it is handled by "Route P"
(`ore_reeFixed_F4_m1_routeP`, in `Gauss.M1Main`).  This file only repackages that result.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

/-- **`²F₄(8)`** (via Route P, `ore_reeFixed_F4_m1_routeP`). The split torus `(ℤ/7)²` has no element acting fixed-point-freely on
`U` (all 24 positive-root characters `u^{E_j(β)}` — no pair `(x,y)` avoids them), so the
Ellers–Gordeev step needs a different regular element/pair of subgroups. -/
theorem ore_reeFixed_F4_m1 {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (hK : Nat.card K = 2 ^ (2 * 1 + 1)) :
    commutatorSet (reeFixed ReeTag.F4 K 1) = Set.univ :=
  ore_reeFixed_F4_m1_routeP hK

end CFSG.LeanEval.Ore
