module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.CommWidth
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived

/-! # Nikolov–Segal: assembly -/

public section

namespace NikolovSegal

universe u

/-- Strong completeness, conditional on the classification statement. -/
theorem nikolov_segal (hCFSG : TauCeti.ClassificationStatement.{0})
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hG : ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤)
    (H : Subgroup G) [H.FiniteIndex] : IsOpen (H : Set G) :=
  have h := TauCeti.classificationStatement_of_zero.{u} hCFSG
  isOpen_of_finiteIndex (commWidthBound_of_classification h) (relCommBound_of_classification h)
    (powerWidthSimple_of_classification h) (outDerivedBound_of_classification h) G hG H

/-- Strong completeness from the classification and the two deep inputs of `Inputs/Deep.lean`
(Mann–Shalev growth of maximal subgroups of almost simple groups; NS12 Theorem T1).  This is the
milestone that does not depend on `Inputs/Deep.lean`'s open proofs. -/
theorem nikolov_segal_of_deep (hCFSG : TauCeti.ClassificationStatement.{0})
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hM : RelComm.MaxSubgroupGrowthASWeak.{u}) (hT1 : KeyThm.TwistedQuasisimple.{u})
    (hG : ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤)
    (H : Subgroup G) [H.FiniteIndex] : IsOpen (H : Set G) :=
  have h := TauCeti.classificationStatement_of_zero.{u} hCFSG
  isOpen_of_finiteIndex (commWidthBound_of_classification h) (relCommBound_of_hyps h hM hT1)
    (powerWidthSimple_of_classification h) (outDerivedBound_of_classification h) G hG H

end NikolovSegal
