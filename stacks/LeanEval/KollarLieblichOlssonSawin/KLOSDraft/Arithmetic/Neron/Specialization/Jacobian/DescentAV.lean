module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.FaithfullyFlatStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Integral

set_option maxSynthPendingDepth 3

/-!
# Descent of being an abelian variety along field extensions

If the base change of a group scheme `J` over `K` to a field extension `K'` is an abelian
variety, then so is `J`. This rests on fpqc descent of properness, separatedness, finite
type, quasi-compactness and geometric integrality along `Spec K' → Spec K`.

## Main results
* `KLOS.Neron.Spec.Pless.specMap_mem_fpqc` : `Spec K' → Spec K` is surjective, flat, quasi-compact.
* `KLOS.Neron.Spec.Pless.isProper_of_snd`, `isSeparated_of_snd`, `locallyOfFiniteType_of_snd`,
  `quasiCompact_of_snd`, `geometricallyIntegral_of_snd` : descent of the respective
  properties of `f` from its base change.
* `KLOS.Neron.Spec.Pless.isAbelianVariety_of_baseChange` : `IsAbelianVariety K' (J_{K'})`
  implies `IsAbelianVariety K J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u
namespace KLOS.Neron.Spec.Pless


section General

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The base change morphism `Spec K' ⟶ Spec K` is faithfully flat and quasi-compact. -/
lemma specMap_mem_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
  refine ⟨⟨?_, flat_spec_map_algebraMap K K'⟩, inferInstance⟩
  exact ⟨fun y => ⟨(default : Spec (.of K')), Subsingleton.elim _ _⟩⟩

lemma isProper_of_snd (h : IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))) :
    IsProper f :=
  haveI := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsProper)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (specMap_mem_fpqc (K := K) (K' := K')) h

lemma isSeparated_of_snd (h : IsSeparated (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))) :
    IsSeparated f :=
  haveI := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsSeparated)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (specMap_mem_fpqc (K := K) (K' := K')) h

lemma locallyOfFiniteType_of_snd
    (h : LocallyOfFiniteType (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))) :
    LocallyOfFiniteType f :=
  MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (specMap_mem_fpqc (K := K) (K' := K')) h

lemma quasiCompact_of_snd
    (h : QuasiCompact (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))) :
    QuasiCompact f :=
  MorphismProperty.of_pullback_snd_of_descendsAlong (P := @QuasiCompact)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (specMap_mem_fpqc (K := K) (K' := K')) h

lemma geometricallyIntegral_of_snd
    (h : GeometricallyIntegral (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))) :
    GeometricallyIntegral f := by
  have h1 : GeometricallyReduced (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K')))) := by
    have := (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h)
    exact this.1
  have h2 : GeometricallyIrreducible (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K')))) := by
    have := (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h)
    exact this.2
  have := (geometricallyReduced_iff_baseChange_fieldExtension K K' f).2 h1
  have := (geometricallyIrreducible_iff_baseChange_fieldExtension K K' f).2 h2
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

end General

open KLOS.MordellWeil.Weak.Spreading in
/-- **Descent of abelian varieties along field extensions.** If the base change `J_{K'}` of a
commutative group scheme `J` over `K` to an extension `K'/K` is an abelian variety, so is `J`.
(Proper, separated, finite type descend along the fpqc cover `Spec K' → Spec K`; geometric
reducedness and irreducibility descend by `geometricallyReduced_iff_baseChange_fieldExtension`
and `geometricallyIrreducible_iff_baseChange_fieldExtension`; integrality of `J` follows from
geometric integrality since the base is a point.) -/
theorem isAbelianVariety_of_baseChange {K : Type u} [Field K] (K' : Type u) [Field K']
    [Algebra K K'] (J : Over (Spec (.of K))) [GrpObj J]
    [IsAbelianVariety K' (restrictGrpObj K' J)] : IsAbelianVariety K J := by
  have hA : IsAbelianVariety K' (restrictGrpObj K' J) := inferInstance
  set g := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  have hp : (restrictGrpObj K' J).hom = pullback.snd J.hom g := rfl
  have h1 : IsProper (pullback.snd J.hom g) := by rw [← hp]; exact hA.toIsProperVariety.toIsProper
  have h2 : IsSeparated (pullback.snd J.hom g) := by rw [← hp]; exact hA.toIsProperVariety.toIsVariety.toIsSeparated
  have h3 : LocallyOfFiniteType (pullback.snd J.hom g) := by rw [← hp]; exact hA.toIsProperVariety.toIsVariety.toLocallyOfFiniteType
  have h4 : QuasiCompact (pullback.snd J.hom g) := by rw [← hp]; exact hA.toIsProperVariety.toIsVariety.toQuasiCompact
  have h5 : GeometricallyIntegral (pullback.snd J.hom g) := by rw [← hp]; exact hA.toGeometricallyIntegral
  have hgi := geometricallyIntegral_of_snd J.hom h5
  have hint : IsIntegral J.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton J.hom
  have : IsProper J.hom := isProper_of_snd J.hom h1
  have : IsSeparated J.hom := isSeparated_of_snd J.hom h2
  have : LocallyOfFiniteType J.hom := locallyOfFiniteType_of_snd J.hom h3
  have : QuasiCompact J.hom := quasiCompact_of_snd J.hom h4
  exact @IsAbelianVariety.mk K _ J _ (@IsProperVariety.mk K _ _ _ (@IsVariety.mk K _ _ _ hint _ _ _) _) hgi
end KLOS.Neron.Spec.Pless
end
