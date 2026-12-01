module

public import LeanEval.NikolovSegal.Defs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.NikolovSegal.Inputs.RelComm.Assemble
public import LeanEval.NikolovSegal.Inputs.RelComm.Interface
public import LeanEval.NikolovSegal.Inputs.RelComm.Subdirect
public import LeanEval.NikolovSegal.Inputs.RelComm.AutBound
public import LeanEval.NikolovSegal.Inputs.RelComm.UnionBound
public import LeanEval.NikolovSegal.Inputs.KeyThm.Interface
public import LeanEval.NikolovSegal.Inputs.TwoGen
public import LeanEval.NikolovSegal.Inputs.RelComm.Gens
public import LeanEval.NikolovSegal.Inputs.RelComm.Abs
public import LeanEval.NikolovSegal.Inputs.RelComm.G0
public import LeanEval.NikolovSegal.Inputs.RelComm.LiftAb
public import LeanEval.NikolovSegal.Inputs.RelComm.KT.Basic
public import LeanEval.NikolovSegal.Inputs.RelComm.KT.Datum
public import LeanEval.NikolovSegal.Inputs.RelComm.KT.Soluble
public import LeanEval.NikolovSegal.Inputs.RelComm.Fpp
public import LeanEval.NikolovSegal.Inputs.RelComm.FourFactors
public import LeanEval.NikolovSegal.Inputs.Deep

/-! # Input C from the classification (sub-lead `relcomm`, see `BLUEPRINT-relcomm.md`) -/

public section

namespace NikolovSegal

universe u

/-- **C given the simple-group inputs** (`RelComm/Interface.lean`). -/
theorem relCommBound_of_hyps (hCFSG : TauCeti.ClassificationStatement.{u})
    (hM : RelComm.MaxSubgroupGrowthASWeak.{u}) (hT1 : KeyThm.TwistedQuasisimple.{u}) :
    RelCommBound.{u} :=
  RelComm.relCommBound_of_gens_abs (RelComm.gensBound_of_classification hCFSG hM)
    (RelComm.absBound_of_classification hCFSG hM hT1)

/-- **I2.** From the classification, through the two deep inputs of `Inputs/Deep.lean`. -/
theorem relCommBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    RelCommBound.{u} :=
  relCommBound_of_hyps hCFSG (maxSubgroupGrowthASWeak_of_classification hCFSG)
    (twistedQuasisimple_of_classification hCFSG)

end NikolovSegal
