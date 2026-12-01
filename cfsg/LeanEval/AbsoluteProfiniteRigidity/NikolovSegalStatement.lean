module

public import LeanEval.AbsoluteProfiniteRigidity.Basic

/-!
# The statement of Nikolov–Segal (node NS)

The statement only; the proof (from the classification) is in `Submission/NikolovSegal.lean`.
Keeping the statement separate means that the bulk of the development does not import the
vendored Nikolov–Segal development `Submission/NS/` (whose instances and simp lemmas would
otherwise leak into every file); only `Submission/Main.lean` imports the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

/-- A topological group is topologically finitely generated if some finite set generates a dense
abstract subgroup (same definition as LeanEval's `nikolov_segal`). -/
def IsTopologicallyFinitelyGenerated
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤

/-- **Nikolov–Segal** (Annals 165 (2007), Thm 1.1), for groups in `Type`: in a topologically
finitely generated profinite group every subgroup of finite index is open. -/
def NikolovSegalStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G],
    IsTopologicallyFinitelyGenerated G → ∀ (H : Subgroup G) [H.FiniteIndex], IsOpen (H : Set G)

end AbsoluteProfiniteRigidity.Submission
