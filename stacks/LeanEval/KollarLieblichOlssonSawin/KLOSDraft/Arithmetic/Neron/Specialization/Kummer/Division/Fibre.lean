module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FibrewiseCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.FlatFibers
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

set_option maxSynthPendingDepth 3

/-!
# Node KR-S2 (a, b): fibrewise reduction for endomorphisms of schemes over `S`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.Division

variable {S : Scheme.{u}} (J : Over S) (n : J ⟶ J) {T : Scheme.{u}} (g' : T ⟶ S)

/-- The base change of `n` to `T`, on underlying schemes. -/
abbrev bc : pullback J.hom g' ⟶ pullback J.hom g' := ((Over.pullback g').map n).left

theorem bc_fst : bc J n g' ≫ pullback.fst J.hom g' = pullback.fst J.hom g' ≫ n.left :=
  pullback.lift_fst _ _ _

theorem bc_snd : bc J n g' ≫ pullback.snd J.hom g' = pullback.snd J.hom g' :=
  pullback.lift_snd _ _ _

theorem isPullback_bc : IsPullback (bc J n g') (pullback.fst J.hom g') (pullback.fst J.hom g')
    n.left := by
  have hn : n.left ≫ J.hom = J.hom := Over.w n
  have h2 : IsPullback (pullback.snd J.hom g') (pullback.fst J.hom g') g' J.hom :=
    (IsPullback.of_hasPullback J.hom g').flip
  refine IsPullback.of_right (h₁₂ := pullback.snd J.hom g') (h₂₂ := J.hom) ?_ ?_ h2
  · rw [bc_snd, hn]; exact h2
  · exact bc_fst J n g'

/-- Property transfer: `fiberHom` is a base change of `n.left` along the fibre inclusion, hence
isomorphic over `bc` to the base change of `n` to the residue field. -/
theorem exists_iso_fiberHom (s : S) :
    ∃ e : (n.left ≫ J.hom).fiber s ≅ pullback J.hom (S.fromSpecResidueField s),
      e.hom ≫ bc J n (S.fromSpecResidueField s) =
        Stacks.Flatness.fiberHom n.left J.hom s := by
  have h1 := Stacks.Flatness.isPullback_fiberHom n.left J.hom s
  have h2 := isPullback_bc J n (S.fromSpecResidueField s)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_fst _ _ h2⟩


variable {J n} in
theorem fiberHom_of_bc (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (h : ∀ s : S, P (bc J n (S.fromSpecResidueField s))) (s : S) :
    P (Stacks.Flatness.fiberHom n.left J.hom s) := by
  obtain ⟨e, he⟩ := exists_iso_fiberHom J n s
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso P e.hom _).2 (h s)

/-- Flatness of `n` from flatness of the base changes to residue fields. -/
theorem flat_of_bc [IsLocallyNoetherian S] [Flat J.hom] [LocallyOfFiniteType J.hom]
    (h : ∀ s : S, Flat (bc J n (S.fromSpecResidueField s))) : Flat n.left := by
  have : IsLocallyNoetherian J.left := LocallyOfFiniteType.isLocallyNoetherian J.hom
  have : Flat (n.left ≫ J.hom) := by rw [Over.w n]; infer_instance
  refine flat_of_flat_fiberHom n.left J.hom (fun s => ?_)
  obtain ⟨e, he⟩ := exists_iso_fiberHom J n s
  have := h s
  have he' : Flat e.hom := inferInstance
  rw [← he]
  exact MorphismProperty.comp_mem (@Flat) e.hom _ he' this

/-- The geometric fibre of `n.left` over `y` is a base change of the residue-field base change. -/
theorem etale_fiber_of_bc (y : J.left) (hE : Etale (bc J n (S.fromSpecResidueField (J.hom y)))) :
    Etale (n.left.fiberToSpecResidueField y) := by
  have hn : n.left ≫ J.hom = J.hom := Over.w n
  set g' := S.fromSpecResidueField (J.hom y) with hg'
  let ι : Spec (J.left.residueField y) ⟶ pullback J.hom g' :=
    pullback.lift (J.left.fromSpecResidueField y) (Spec.map (J.hom.residueFieldMap y))
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField J.hom y).symm
  have hι : ι ≫ pullback.fst J.hom g' = J.left.fromSpecResidueField y := pullback.lift_fst _ _ _
  let t : n.left.fiber y ⟶ pullback J.hom g' :=
    pullback.lift (n.left.fiberι y) (n.left.fiberToSpecResidueField y ≫ ι ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc ι, hι,
        ← Category.assoc, ← Scheme.Hom.fiber_fac n.left y, Category.assoc, hn])
  have ht : t ≫ pullback.fst J.hom g' = n.left.fiberι y := pullback.lift_fst _ _ _
  have hsq : IsPullback t (n.left.fiberToSpecResidueField y) (bc J n g') ι := by
    refine IsPullback.of_right (h₁₂ := pullback.fst J.hom g') (h₂₂ := pullback.fst J.hom g') ?_ ?_
      (isPullback_bc J n g').flip
    · rw [ht, hι]; exact IsPullback.of_hasPullback n.left (J.left.fromSpecResidueField y)
    · apply pullback.hom_ext
      · rw [Category.assoc, bc_fst, ← Category.assoc, ht, Category.assoc, ← Category.assoc,
          Scheme.Hom.fiber_fac, Category.assoc, hι]
      · rw [Category.assoc, bc_snd, Category.assoc]
        exact pullback.lift_snd _ _ _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq hE

/-- Locally of finite type over a locally Noetherian target is locally of finite presentation. -/
theorem lfp_of_lft {X Y : Scheme.{u}} [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [LocallyOfFiniteType f] : LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)]
  intro U V e
  have h : (f.appLE U V e).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› U V e
  haveI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian U
  exact RingHom.FinitePresentation.of_finiteType.1 h

/-- Étaleness of `n` from étaleness of the base changes to residue fields. -/
theorem etale_of_bc [IsLocallyNoetherian S] [Flat J.hom] [LocallyOfFinitePresentation J.hom]
    (h : ∀ s : S, Etale (bc J n (S.fromSpecResidueField s))) : Etale n.left := by
  have : Flat n.left := flat_of_bc J n fun s => by have := h s; infer_instance
  have : IsLocallyNoetherian J.left := LocallyOfFiniteType.isLocallyNoetherian J.hom
  have : LocallyOfFiniteType n.left := by
    have : LocallyOfFiniteType (n.left ≫ J.hom) := by rw [Over.w n]; infer_instance
    exact locallyOfFiniteType_of_comp n.left J.hom
  have : LocallyOfFinitePresentation n.left := lfp_of_lft n.left
  exact etale_of_flat_of_fibers_finite_separable n.left fun y =>
    (etale_iff_iso_coproduct_spectra_finite_separable (J.left.residueField y)
      (n.left.fiberToSpecResidueField y)).1 (etale_fiber_of_bc J n y (h _))

/-- Surjectivity of `n` from surjectivity of the base changes to residue fields. -/
theorem surjective_of_bc (h : ∀ s : S, Surjective (bc J n (S.fromSpecResidueField s))) :
    Surjective n.left := by
  refine ⟨fun y => ?_⟩
  have hy : y ∈ Set.range (pullback.fst J.hom (S.fromSpecResidueField (J.hom y))) := by
    rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecResidueField]; rfl
  obtain ⟨v, hv⟩ := hy
  obtain ⟨v', hv'⟩ := (h (J.hom y)).surj v
  refine ⟨pullback.fst J.hom (S.fromSpecResidueField (J.hom y)) v', ?_⟩
  rw [← Scheme.Hom.comp_apply, ← bc_fst, Scheme.Hom.comp_apply, hv', hv]

/-- Finiteness of `n` (ZMT: proper and quasi-finite) once it is étale. -/
theorem isFinite_of_etale [IsProper J.hom] [Etale n.left] : IsFinite n.left := by
  have : IsProper (n.left ≫ J.hom) := by rw [Over.w n]; infer_instance
  have : IsProper n.left := IsProper.of_comp n.left J.hom
  have := (locallyQuasiFinite_of_etale n.left).2
  exact IsFinite.of_isProper_of_locallyQuasiFinite n.left

end KLOS.Neron.Spec.Division
end
