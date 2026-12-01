module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Gowers.Final
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Skeleton

/-! # The facts of `KeyThm/Interface.lean` from the classification (sub-lead `quasisimple`) -/

public section

namespace NikolovSegal.KeyThm

universe u

theorem quasisimpleCommWidth_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    QuasisimpleCommWidth.{u} :=
  NikolovSegal.Quasisimple.quasisimpleCommWidth_of_blau
    (NikolovSegal.Quasisimple.commWidthSimple_of_classification hCFSG)
    (NikolovSegal.Quasisimple.dstarLeafBlau_of_classification hCFSG)

/-- CFSG-free. -/
theorem gowersTrick : GowersTrick.{u} :=
  Gowers.gowers_trick

end NikolovSegal.KeyThm
