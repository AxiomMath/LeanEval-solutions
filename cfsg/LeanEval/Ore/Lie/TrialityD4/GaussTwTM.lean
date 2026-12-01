module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwCoord

/-!
# ³D₄: the `D₄` module matrix `tM` of a twisted element (shared by items I3(B), I3(C)).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4 CFSG.TauCetiBridge.BigCell

variable {K : Type} [Field K] {σ : K →+* K}

/-- The `D₄` module matrix of a twisted element. -/
@[expose] def tM (U : twistedGroup σ) : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K :=
  natMat d4 K (((U : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))

theorem tM_mul (a b : twistedGroup σ) : tM (a * b) = tM a * tM b := by
  simp only [tM, Subgroup.coe_mul, Units.val_mul, map_mul]

theorem tM_one : tM (1 : twistedGroup σ) = 1 := by
  simp [tM]

end CFSG.LeanEval.Ore.TrialityD4Core
