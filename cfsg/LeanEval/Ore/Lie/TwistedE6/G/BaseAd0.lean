module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import CFSG.LieType.Steinberg.Isogeny.TwistedE6

/-!
# ²E₆ base case (I3-base, adjoint route), layer Ad0: the adjoint matrix `tM` of a fixed point

`tM θ V = natMat E₆ k (e6IsogenyFixed θ V)`, graded by `wtF` of the generic F₄ layer (`F4/GaussH2*`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Isogeny
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.LeanEval.Ore.Chev

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- The adjoint `E₆` matrix of a fixed point of the twisted group. -/
@[expose] def tM (V : fixedGroup k θ) :
    Matrix (Fin (nLab TwistTag.E6.tag)) (Fin (nLab TwistTag.E6.tag)) k :=
  natMat TwistTag.E6.tag k
    ((e6IsogenyFixed θ V : ModGL TwistTag.E6.tag k) : Module.End k (RootModule TwistTag.E6.tag k))

theorem tM_mul (a b : fixedGroup k θ) : tM (a * b) = tM a * tM b := by
  simp only [tM, map_mul, Units.val_mul]

theorem tM_one : tM (1 : fixedGroup k θ) = 1 := by
  simp [tM]

end CFSG.LeanEval.Ore.TwistedE6Core
