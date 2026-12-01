module

public import LeanEval.NikolovSegal.ChallengeDeps
public import Comparator.Solution
public import LeanEval.NikolovSegal.Main

open LeanEval.GroupTheory

public section

theorem nikolov_segal (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsTopologicallyFinitelyGenerated G)
    (H : Subgroup G) [H.FiniteIndex] :
    IsOpen (H : Set G) := by
  exact NikolovSegal.nikolov_segal CFSGComparator.classification.{0} G hG H
