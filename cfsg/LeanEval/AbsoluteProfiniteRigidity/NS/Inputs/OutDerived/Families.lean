module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Leaves
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.LieBounds
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.SmallRee
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Finite
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import CFSG.RankThree.PartOne.CTP.StrongPBridgeRest
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! # Out(S) has uniformly bounded derived length (per-family input)

Assembly from the leaves of `Leaves.lean` via `Quasisimple.simple_cases` and `seitzBridge`. -/

public section

namespace NikolovSegal.OutDerived

universe u

open CFSG.Blueprint in
/-- Every Lie-type carrier has `DL _ 5` or is the Tits group (handled by the finite part). -/
theorem dl_lie (ℓf : ℕ) (hT : ∀ h : TauCeti.LieTypeIndex.tits.Valid,
      DL (TauCeti.ValidLieTypeIndex.Group ⟨.tits, h⟩) ℓf)
    (d : TauCeti.ValidLieTypeIndex) : DL d.Group (max 5 ℓf) := by
  obtain ⟨t, n, r, f, hadm, hm, -, hTits, hSuz⟩ :=
    CFSG.RankThree.PartOne.CTP.seitzBridge d.Group d.1 ⟨d.2, ⟨MulEquiv.refl _⟩⟩
  rcases hm with ⟨-, hc⟩ | ⟨-, ht, hch⟩ | ⟨-, ht, hree⟩ | ⟨-, -, hsz⟩
  · exact (dl_classical_proof hc).mono (le_max_left _ _)
  · exact (dl_chevalley_proof ht hch).mono (le_max_left _ _)
  · have ht' : t = .twistedG2 ∨ t = .twistedF4 ∨ t = .Tits := by
      simpa [reeTitsTags] using ht
    rcases ht' with rfl | rfl | rfl
    · exact (dl_smallRee_proof hree).mono (by omega)
    · exact (dl_largeRee_proof hree).mono (by omega)
    · obtain ⟨-, -, h0, h2, h1⟩ := hadm
      obtain ⟨d, hd⟩ := d
      have := hTits ⟨rfl, h0, h2, h1⟩
      subst this
      exact (hT hd).mono (le_max_right _ _)
  · exact (dl_suzuki_proof hsz).mono (by omega)

/-- Out(S) has derived length at most `ℓ`, uniformly. -/
theorem outer_derivedSeries_bound (hCFSG : TauCeti.ClassificationStatement.{u}) :
    ∃ ℓ : ℕ, ∀ (X : Type u) [Group X] [Finite X] [IsSimpleGroup X], ¬ IsMulCommutative X →
      derivedSeries (MulAut X ⧸ (MulAut.conj (G := X)).range) ℓ = ⊥ := by
  obtain ⟨ℓf, hA6, hT, hS⟩ := dl_finite_part_proof
  refine ⟨max 5 ℓf, fun X _ _ _ hnc => ?_⟩
  have key := NikolovSegal.Quasisimple.simple_cases hCFSG (fun S _ => DL S (max 5 ℓf))
    (fun e h => h.of_equiv e)
    (fun n hn => by
      refine DL.of_equiv MulEquiv.ulift.symm ?_
      by_cases h6 : n = 6
      · subst h6; exact hA6.mono (by omega)
      · exact (dl_alternating_proof (by omega)).mono (by omega))
    (fun d => DL.of_equiv MulEquiv.ulift.symm (dl_lie ℓf hT d))
    (fun s => DL.of_equiv MulEquiv.ulift.symm ((hS s).mono (le_max_right _ _)))
    X ⟨inferInstance, inferInstance, hnc⟩
  exact key

end NikolovSegal.OutDerived
