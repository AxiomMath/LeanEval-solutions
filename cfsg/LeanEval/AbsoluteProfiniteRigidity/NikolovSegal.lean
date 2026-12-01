module

public import LeanEval.AbsoluteProfiniteRigidity.NikolovSegalStatement
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Main

/-!
# Nikolov–Segal, as used here (node NS; the only place CFSG enters)

The theorem of the `nikolov_segal` team, vendored into this
folder.

Main results: `nikolov_segal` (finite-index subgroups of a topologically finitely generated
profinite group are open; Nikolov–Segal, Ann. of Math. 2007) and
`nikolovSegalStatement_of_classification`, which feeds P2 in `Profinite.lean`. Used in
Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

/-- NS: Nikolov–Segal, conditional on the classification. -/
theorem nikolov_segal (hCFSG : TauCeti.ClassificationStatement.{0})
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsTopologicallyFinitelyGenerated G)
    (H : Subgroup G) [H.FiniteIndex] :
    IsOpen (H : Set G) :=
  NikolovSegal.nikolov_segal hCFSG G hG H

/-- `NikolovSegalStatement` from the classification. -/
theorem nikolovSegalStatement_of_classification (hCFSG : TauCeti.ClassificationStatement.{0}) :
    NikolovSegalStatement :=
  fun G _ _ _ _ _ hG H _ => nikolov_segal hCFSG G hG H

end AbsoluteProfiniteRigidity.Submission
