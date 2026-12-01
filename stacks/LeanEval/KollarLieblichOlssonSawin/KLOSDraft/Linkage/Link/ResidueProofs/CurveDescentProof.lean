module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.CurveDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Embed

set_option maxSynthPendingDepth 3

/-!
# Descent of a curve from `X_K` to `X` (step C2)

Proof of step C2 of the residue-field argument in the KLOS linkage chain: a closed integral curve
`W₁` in the base change `X_K = Xres f p` which maps by a closed immersion onto its image in `X`
descends, i.e. the reduced image `Z` satisfies `redSub Z ≅ redSub W₁` and all relevant properties
transfer.

## Main results
* `KLOS.Link.Res.exists_iso_redSub` : a closed immersion from a reduced scheme identifies the
  source with the reduced subscheme on its image.
* `KLOS.Link.Res.curve_of_descent` : the descent statement for closed integral curves (C2).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

namespace Res

variable {k : Type u} [Field k] {X : Scheme.{u}}

instance (Z : Set X) : IsReduced (redSub Z) :=
  inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal _).subscheme)

/-- A closed immersion from a reduced scheme: the reduced image is its source. -/
theorem exists_iso_redSub {Y : Scheme.{u}} [IsReduced Y] (j : Y ⟶ X) [IsClosedImmersion j] :
    ∃ e : Y ≅ redSub (Set.range j), e.hom ≫ redSubι (Set.range j) = j := by
  have hcl : IsClosed (Set.range j) := j.isClosedEmbedding.isClosed_range
  have hrad : j.ker.radical ≤ j.ker := by
    show j.ker.radical ≤ Scheme.IdealSheafData.ofIdeals _
    rw [Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    simp only [Scheme.IdealSheafData.radical_ideal]
    have hrk : (RingHom.ker (j.app U).hom).IsRadical := by
      intro x ⟨n, hn⟩
      have : (j.app U).hom x ^ n = 0 := by simpa using hn
      simpa using IsReduced.eq_zero _ ⟨n, this⟩
    exact (hrk.radical_le_iff).2 (j.ideal_ker_le U)
  have hsupp : (j.ker.support : Set X) = Set.range j := by
    rw [Scheme.Hom.support_ker, hcl.closure_eq]
  have hrid : redIdeal (Set.range j) = j.ker.radical := by
    unfold redIdeal
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := j.ker)]
    congr 1
    apply TopologicalSpace.Closeds.ext
    simp [hcl.closure_eq, hsupp]
  have hker : (redSubι (Set.range j)).ker = j.ker := by
    show (redIdeal (Set.range j)).subschemeι.ker = j.ker
    rw [Scheme.IdealSheafData.ker_subschemeι, hrid]
    exact le_antisymm hrad (Scheme.IdealSheafData.le_radical _)
  let f' := IsClosedImmersion.lift (redSubι (Set.range j)) j hker.le
  have hf' : f' ≫ redSubι (Set.range j) = j := IsClosedImmersion.lift_fac _ _ _
  haveI : IsIso f' := IsClosedImmersion.isIso_of_ker_eq j (redSubι (Set.range j)) f' hf' hker.symm
  exact ⟨asIso f', hf'⟩

theorem resSec_pr (f : X ⟶ Spec (.of k)) (p : X) :
    resSec f p ≫ resPr f p = X.fromSpecResidueField p :=
  Limits.pullback.lift_fst _ _ _

theorem resPt_pr (f : X ⟶ Spec (.of k)) (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) :
    resPt f p q φ hφ ≫ resPr f p = X.fromSpecResidueField q :=
  Limits.pullback.lift_fst _ _ _

/-- **C2** (descent): a closed integral curve `W₁ ⊂ X_K` mapping by a closed immersion to `X` has
image `Z` with `redSub Z ≅ redSub W₁`; all the properties transfer. -/
theorem curve_of_descent (p q : X) [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k))
    (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q)
    (W : Set (Xres f p)) (hWc : IsClosed W) (hWi : IsIrreducible W)
    (hWd : topologicalKrullDim W = 1) (hsec : Set.range (resSec f p) ⊆ W)
    (hpt : Set.range (resPt f p q φ hφ) ⊆ W)
    (hW : IsClosedImmersion (redSubι W ≫ resPr f p))
    (w : redSub W) (hw : redSubι W w ∈ Set.range (resSec f p))
    (hbij : Function.Bijective ((redSub W).Γevaluation w))
    (hreg : IsRegularLocalRing ((redSub W).presheaf.stalk w)) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ topologicalKrullDim Z = 1 ∧ q ∈ Z ∧
      ∃ z : redSub Z, redSubι Z z = p ∧ Function.Bijective ((redSub Z).Γevaluation z).hom ∧
        IsRegularLocalRing ((redSub Z).presheaf.stalk z) := by
  let j : redSub W ⟶ X := redSubι W ≫ resPr f p
  obtain ⟨e, he⟩ := exists_iso_redSub j
  have hrange : Set.range j = (resPr f p) '' W := by
    have h2 : Set.range j = (resPr f p) '' Set.range (redSubι W) := by
      show Set.range ((resPr f p) ∘ (redSubι W)) = _
      rw [Set.range_comp]
    rw [h2, range_redSubι_of_closed hWc]
  have hjp : j w = p := by
    obtain ⟨c, hc⟩ := hw
    show (resPr f p) (redSubι W w) = p
    rw [← hc]
    have h3 : (resSec f p ≫ resPr f p) c = p := by
      rw [resSec_pr]; exact Scheme.fromSpecResidueField_apply _ _
    exact h3
  refine ⟨Set.range j, j.isClosedEmbedding.isClosed_range, ?_, ?_, ?_, ?_⟩
  · rw [hrange]; exact hWi.image _ (resPr f p).continuous.continuousOn
  · have hd1 : topologicalKrullDim (redSub W) = topologicalKrullDim (Set.range j) :=
      IsHomeomorph.topologicalKrullDim_eq _ (j.isEmbedding.toHomeomorph).isHomeomorph
    have hd2 : topologicalKrullDim (redSub W) = topologicalKrullDim (Set.range (redSubι W)) :=
      IsHomeomorph.topologicalKrullDim_eq _ ((redSubι W).isEmbedding.toHomeomorph).isHomeomorph
    rw [range_redSubι_of_closed hWc] at hd2
    rw [← hd1, hd2, hWd]
  · obtain ⟨c, hc⟩ : Set.Nonempty (Set.univ : Set (Spec (X.residueField q))) := ⟨default, trivial⟩
    have := hpt ⟨c, rfl⟩
    rw [← range_redSubι_of_closed hWc] at this
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    show (resPr f p) (redSubι W y) = q
    rw [hy]
    have h3 : (resPt f p q φ hφ ≫ resPr f p) c = q := by
      rw [resPt_pr]; exact Scheme.fromSpecResidueField_apply _ _
    exact h3
  · refine ⟨e.hom w, ?_, ?_, ?_⟩
    · have := congrArg (fun g : redSub W ⟶ X => g w) he
      exact this.trans hjp
    · have hn := Scheme.Γevaluation_naturality e.hom w
      have rfmb := residueFieldMap_bijective e.hom w
      have hb : Function.Bijective
          ((e.hom.appTop ≫ (redSub W).Γevaluation w).hom) := by
        haveI : IsIso e.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op))
        have h1 : Function.Bijective (e.hom.appTop).hom :=
          ConcreteCategory.bijective_of_isIso _
        exact hbij.comp h1
      rw [← hn] at hb
      exact (Function.Bijective.of_comp_iff' rfmb _).1 hb
    · haveI := hreg
      exact IsRegularLocalRing.of_ringEquiv
        (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv.symm

end Res

end Link

end KLOS

end
