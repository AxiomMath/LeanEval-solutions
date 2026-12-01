module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Families
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! # Input O from the classification (sub-lead `powers`) -/

public section

namespace NikolovSegal

universe u

/-- `ClassificationStatement` descends from `Type u` to `Type` (via `ULift`). -/
theorem classification_down (hCFSG : TauCeti.ClassificationStatement.{u}) :
    TauCeti.ClassificationStatement.{0} := by
  rw [TauCeti.classificationStatement_iff] at hCFSG ⊢
  intro G _ _ _
  haveI : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
  haveI : IsSimpleGroup (ULift.{u} G) :=
    MulEquiv.isSimpleGroup (MulEquiv.ulift (α := G) : ULift.{u} G ≃* G)
  obtain ⟨i, ⟨e⟩⟩ := hCFSG (ULift.{u} G)
  exact ⟨i, ⟨(MulEquiv.ulift (α := G) : ULift.{u} G ≃* G).symm.trans e⟩⟩

/-- **I4.** -/
theorem outDerivedBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    OutDerivedBound.{u} := by
  obtain ⟨ℓ, hℓ⟩ := OutDerived.outer_derivedSeries_bound hCFSG
  exact OutDerived.outDerivedBound_of_outer ℓ hℓ

end NikolovSegal
