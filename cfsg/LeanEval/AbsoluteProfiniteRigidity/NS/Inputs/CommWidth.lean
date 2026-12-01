module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Final
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.QSAssembly

/-! # Input B from the classification (sub-lead `keythm`) -/

public section

namespace NikolovSegal

universe u

/-- **I1.** -/
theorem commWidthBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    CommWidthBound.{u} :=
  KeyThm.commWidthBound_of_twistedCoverQS (KeyThm.twistedCoverQS_of_classification hCFSG)

end NikolovSegal
