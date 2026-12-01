module

public import LeanEval.NikolovSegal.ChallengeDeps
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.NikolovSegal.Main

open LeanEval.GroupTheory

public section

theorem nikolov_segal (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsTopologicallyFinitelyGenerated G)
    (H : Subgroup G) [H.FiniteIndex]
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    IsOpen (H : Set G) := by
  exact NikolovSegal.nikolov_segal hCFSG G hG H
