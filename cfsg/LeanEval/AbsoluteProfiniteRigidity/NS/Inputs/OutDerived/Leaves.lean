module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Open.StatedDefs
public import CFSG.Blueprint.Catalog

/-! # Per-family derived-length bounds for `Out(S)` (leaves; see `OutDerived/BLUEPRINT.md`)

`DL G d` : the `d`-th derived subgroup of the corpus group `Outer G = MulAut G ⧸ Inn G` is trivial. -/

public section

namespace NikolovSegal.OutDerived

open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

@[expose] def DL (G : Type*) [Group G] (d : ℕ) : Prop := derivedSeries (Outer G) d = ⊥

theorem DL.mono {G : Type*} [Group G] {d d' : ℕ} (h : DL G d) (hd : d ≤ d') : DL G d' :=
  eq_bot_iff.2 ((derivedSeries_antitone (G := Outer G) hd).trans h.le)

theorem DL.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {d : ℕ} (h : DL G d) :
    DL H d := by
  unfold DL at *
  rw [← map_derivedSeries_eq (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).surjective,
    h, Subgroup.map_bot]

theorem DL.of_solvable {G : Type*} [Group G] (h : Group.IsSolvable (Outer G)) : ∃ d, DL G d :=
  (Group.isSolvable_def _).1 h

/-! The leaves are proved in `LieBounds`, `SmallRee` and `Finite` (`dl_*_proof`). -/

end NikolovSegal.OutDerived
