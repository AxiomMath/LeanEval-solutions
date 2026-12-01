module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Assemble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Subdirect
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.AutBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.UnionBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Abs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftAb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Soluble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Fpp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.FourFactors
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Deep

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
