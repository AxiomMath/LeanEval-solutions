module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Abstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Affine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Plumbing
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UniversallyBoundedFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

set_option maxSynthPendingDepth 3

/-!
# Galois descent of the Picard functor (same site)

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

/-- `Spec L'' ⟶ Spec L` is surjective for a field extension. -/
instance surjective_specMap_algebraMap (L L'' : Type u) [Field L] [Field L''] [Algebra L L'']
    [FiniteDimensional L L''] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap L L''))) :=
  inferInstance

/-- `Spec L'' ⟶ Spec L` is finite locally free for a finite field extension. -/
instance isFiniteLocallyFree_specMap_algebraMap (L L'' : Type u) [Field L] [Field L'']
    [Algebra L L''] [FiniteDimensional L L''] :
    Stacks.Morphisms.IsFiniteLocallyFree (Spec.map (CommRingCat.ofHom (algebraMap L L''))) :=
  (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_of_field (k := L) (A := L'')
    ).isFiniteLocallyFree _

/-- `Spec L'' ⟶ Spec L` is locally of finite presentation for a finite field extension. -/
instance lfp_specMap_algebraMap (L L'' : Type u) [Field L] [Field L''] [Algebra L L'']
    [FiniteDimensional L L''] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap L L''))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  show RingHom.FinitePresentation (algebraMap L L'')
  have : Algebra.FinitePresentation L L'' :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.finitePresentation_algebraMap.mpr this

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)

theorem isRepresentable_picardFunctor_of_translates_finiteSeparable
    [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
    [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
    [IsProjectiveVariety L (B.inclusion.map fb)]
    (L'' : Type u) [Field L''] [Algebra L L''] [FiniteDimensional L L''] [Algebra.IsSeparable L L'']
    {X'' : Scheme.{u}} (hX'' : B.Contains X'') (hk'' : B.Contains (Spec (.of L'')))
    (fb'' : B.obj hX'' ⟶ B.obj hk'') (p : B.obj hX'' ⟶ B.obj hX)
    (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb'') (B.inclusion.map fb)
      (Spec.map (CommRingCat.ofHom (algebraMap L L''))))
    (σ'' : Spec (.of L'') ⟶ X'') (hσ'' : σ'' ≫ B.inclusion.map fb'' = 𝟙 _)
    (htrans :
      haveI : IsCurve L'' (B.inclusion.map fb'') := isCurve_of_isPullback_baseChange hp
      haveI : GeometricallyIrreducible (B.inclusion.map fb'') :=
        geometricallyIrreducible_of_isPullback_baseChange hp
      haveI : Smooth (B.inclusion.map fb'') := smooth_of_isPullback_baseChange hp
      haveI : IsProper (B.inclusion.map fb'') := isProper_of_isPullback_baseChange hp
      haveI : IsProjectiveVariety L'' (B.inclusion.map fb'') :=
        isProjectiveVariety_of_isPullback_baseChange hp
      ∀ (T : BigFppfOver B (Spec (.of L'')) hk'')
      (ξ : (picardFunctor B hX'' hk'' fb'').obj (op T))
      (t : (BigFppfOver.toScheme B _ hk'').obj T),
      ∃ g, t ∈ curveNormalizedLocus B hX'' hk'' fb'' σ'' hσ'' T
        ((translate B hX'' hk'' fb'' g).hom.app (op T) ξ)) :
    (picardFunctor B hX hk fb).IsRepresentable := by
  classical
  haveI : IsCurve L'' (B.inclusion.map fb'') := isCurve_of_isPullback_baseChange hp
  haveI : GeometricallyIrreducible (B.inclusion.map fb'') :=
    geometricallyIrreducible_of_isPullback_baseChange hp
  haveI : Smooth (B.inclusion.map fb'') := smooth_of_isPullback_baseChange hp
  haveI : IsProper (B.inclusion.map fb'') := isProper_of_isPullback_baseChange hp
  haveI : IsProjectiveVariety L'' (B.inclusion.map fb'') :=
    isProjectiveVariety_of_isPullback_baseChange hp
  let g : B.obj hk'' ⟶ B.obj hk :=
    B.inclusion.preimage (Spec.map (CommRingCat.ofHom (algebraMap L L'')))
  have hg : B.inclusion.map g = Spec.map (CommRingCat.ofHom (algebraMap L L'')) :=
    B.inclusion.map_preimage _
  have hp' : IsPullback (B.inclusion.map p) (B.inclusion.map fb'') (B.inclusion.map fb)
      (B.inclusion.map g) := hg ▸ hp
  haveI : Surjective (B.inclusion.map g) := hg ▸ inferInstance
  haveI : Stacks.Morphisms.IsFiniteLocallyFree (B.inclusion.map g) := hg ▸ inferInstance
  haveI : LocallyOfFinitePresentation (B.inclusion.map g) := hg ▸ inferInstance
  have hrep'' := isRepresentable_picardFunctor_of_translates B hX'' hk'' fb'' σ'' hσ'' htrans
  obtain ⟨e⟩ := KLOS.MordellWeil.Jacobian.picardFunctor_baseChange_iso B hX hX'' hk hk'' fb fb''
    p g hp'
  obtain ⟨P, ⟨hP⟩⟩ := hrep''.has_representation
  exact isRepresentable_of_descent B hk hk'' g (picardFunctor B hX hk fb)
    (isSheaf_picardFunctor B hX hk fb) (hP.ofIso e.symm)
    (fun n _ v _ => exists_isAffineOpen_forall_mem_picardScheme B hX'' hk'' fb'' σ'' hσ'' htrans hP n v)

end KLOS.MordellWeil.Jacobian.PicDescent

end
