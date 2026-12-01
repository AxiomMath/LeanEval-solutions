module

public import LeanEval.Ore.Sporadic.B.P7.D4
public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.B.P7K.Link

/-!
# Baby Monster, order 7: the sorried inputs of `hodd_7`

The only residual of `BD/Hodd7.lean` is the D4 statement `H_P7D4 xSeven` (subtasks):
every `t^a · k` (`7 ∤ a`, `k ∈ C(t)` a nontrivial 2-element with `k^(o(k)/2)` not 2B) is a commutator.
Here `C(7A) = 7 × 2.L3(4).2`.  Proof route: the permutation-side class cover `P7K.p7K_two_cover_final`
(80640 points) plus a link of `C(xSeven)` to those permutations and commutator witnesses in `B`.
-/

public section

namespace CFSG.LeanEval.Ore.BD

/-- **P7 D4 input**: `t^a k` is a commutator for the 7A element `xSeven` (see `B/P7/D4.lean`). -/
theorem H_P7D4_xSeven :
    CFSG.LeanEval.Ore.P7.H_P7D4
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven.xSeven :=
  P7K.H_P7D4_of_data P7K.p7Link P7K.p7_wit

/-- `T7 = {xSeven}` (definitional). -/
theorem T7_eq : T7 = {CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven.xSeven} := rfl

end CFSG.LeanEval.Ore.BD
