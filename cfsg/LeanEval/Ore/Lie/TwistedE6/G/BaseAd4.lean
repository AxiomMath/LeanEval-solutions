module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd3
public import LeanEval.Ore.Lie.TwistedE6.G.BaseKer

/-!
# ²E₆ base case (I3-base, adjoint route), layer Ad4: non-trivial radical elements have a non-trivial adjoint matrix
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Isogeny CFSG.LeanEval.Ore.Chev
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem tM_one_ne {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) (hne : U ≠ 1) :
    ∃ n : ℕ, ¬ RaisesHt n (tM U - 1) :=
  exists_not_raises (U := (e6IsogenyFixed θ U : ModGL TwistTag.E6.tag k)) (fun h => hne (pos_ker hU h))

theorem tM_one_ne' {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) (hne : V ≠ 1) :
    ∃ n : ℕ, ¬ LowersHt n (tM V - 1) :=
  exists_not_lowers (V := (e6IsogenyFixed θ V : ModGL TwistTag.E6.tag k)) (fun h => hne (neg_ker hV h))

end CFSG.LeanEval.Ore.TwistedE6Core
