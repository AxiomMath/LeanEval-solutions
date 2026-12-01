module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomAlgClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField

set_option maxSynthPendingDepth 3

/-!
# The scheme-theoretic image of an immersion into `ℙᴺ_k` (piece 1 of `exists_projective_model`)

For `Z` integral and geometrically irreducible with an immersion `ν : Z → ℙᴺ_k`, the scheme-theoretic
image `Y` is an integral proper geometrically irreducible `k`-scheme, `Z → Y` is an open immersion
and `Y → ℙᴺ_k` is a closed immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.FreshPair

variable {k : Type u} [Field k] {Z Y : Scheme.{u}}

/-- Geometric irreducibility passes to a target containing a dense open geometrically irreducible
subscheme. -/
theorem geometricallyIrreducible_of_dense_open (φ : Z ⟶ Y) [IsOpenImmersion φ] (g : Y ⟶ Spec (.of k))
    [IsDominant φ] [GeometricallyIrreducible (φ ≫ g)] : GeometricallyIrreducible g := by
  classical
  let K := AlgebraicClosure k
  refine KLOS.Bertini.Step.geometricallyIrreducible_of_irreducibleSpace_algClosure k g K ?_
  haveI hZK : IrreducibleSpace ↥(pullback (φ ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _
      (IsPullback.of_hasPullback (φ ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  let φK := KLOS.Bertini.Step.mapBC g K φ
  have hrange := KLOS.Bertini.Step.range_mapBC g K φ
  have hopen : IsOpenMap (KLOS.Bertini.baseChangeProj g K) :=
    isOpenMap_pullback_fst_specMap_algebraMap k K g
  have hdense : DenseRange φ := IsDominant.denseRange (f := φ)
  have h1 : IsIrreducible (Set.range φK) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ φK.continuous.continuousOn
  have h2 : closure (Set.range φK) = Set.univ := by
    rw [hrange, ← hopen.preimage_closure_eq_closure_preimage
      (Scheme.Hom.continuous _), hdense.closure_eq]
    rfl
  have := h1.closure
  rw [h2] at this
  exact (irreducibleSpace_def _).2 this

variable {N : ℕ} {L : Z.Modules}

/-- **Piece 1**: the scheme-theoretic image of the immersion `ν : Z → ℙᴺ_k`. -/
theorem exists_image_model (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyIrreducible f]
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L] (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    [IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper g)
      (_ : GeometricallyIrreducible g) (φ : Z ⟶ Y)
      (ι : Y ⟶ projectiveSpaceOver N (Spec (.of k))),
      IsOpenImmersion φ ∧ φ ≫ g = f ∧ IsClosedImmersion ι ∧
      φ ≫ ι = Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f ∧
      ι ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k)) = g := by
  classical
  set ν := Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f with hν
  have hνf : ν ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k)) = f :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst s hs f
  haveI : QuasiCompact (ν ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k))) := by
    rw [hνf]; infer_instance
  haveI : QuasiCompact ν := QuasiCompact.of_comp ν (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k))
  haveI : IsIntegral ν.image := Stacks.Chow.isIntegral_image ν
  haveI : IsOpenImmersion ν.toImage := inferInstance
  have hφg : ν.toImage ≫ ν.imageι ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k)) = f := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]; exact hνf
  haveI : GeometricallyIrreducible (ν.toImage ≫ ν.imageι ≫
      (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k))) := by rw [hφg]; infer_instance
  haveI : IsProper (ν.imageι ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k))) := inferInstance
  exact ⟨ν.image, _, inferInstance, inferInstance,
    geometricallyIrreducible_of_dense_open ν.toImage _, ν.toImage, ν.imageι, inferInstance, hφg,
    inferInstance, Scheme.Hom.toImage_imageι ν, rfl⟩

end KLOS.FreshPair

end
