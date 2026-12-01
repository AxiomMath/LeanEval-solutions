module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineComponents

set_option maxSynthPendingDepth 3

/-!
# Smoothness of the Picard scheme and its degree components (any field, given `htrans`)

Copy of `Stacks.PicardFunctor.smoothOfRelativeDimension_picardScheme` with the translation
property `htrans` in place of the separably closed twist lemma.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

attribute [local instance] isZariskiLocalAtSource_smoothOfRelativeDimension

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

/-- The translation property: every point of every value of the Picard functor lies in the
normalized locus of some translate. -/
def Translates : Prop :=
  ∀ (T : BigFppfOver B (Spec (.of k)) hk)
      (ξ : (picardFunctor B hX hk f).obj (op T)) (t : (BigFppfOver.toScheme B _ hk).obj T),
      ∃ g, t ∈ curveNormalizedLocus B hX hk f σ hσ T
        ((translate B hX hk f g).hom.app (op T) ξ)

include σ hσ in
/-- **The Picard scheme is smooth of relative dimension `g`** (any field, given `htrans`). -/
theorem smoothOfRelativeDimension_picardScheme'
    (htrans : Translates B hX hk f σ hσ) :
    SmoothOfRelativeDimension (genus (B.inclusion.map f))
      (B.inclusion.map (picardSchemeOver B hX hk f).hom) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk f
  let U : (picardFunctor B hX hk f).obj (op (baseObj B hk)) → (picardScheme B hX hk f).Opens :=
    fun g => curveNormalizedLocus B hX hk f σ hσ (picardSchemeOver B hX hk f)
      ((translate B hX hk f g).hom.app (op (picardSchemeOver B hX hk f))
        (universalPoint B hX hk f))
  refine IsZariskiLocalAtSource.of_iSup_eq_top U ?_ fun g => ?_
  · refine top_unique fun t _ => ?_
    obtain ⟨g, hg⟩ := htrans _ (universalPoint B hX hk f) t
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨g, hg⟩
  · let e := translateChartIso B hX hk f σ hσ H hH g
    have he : B.inclusion.map e.inv.left ≫
        B.inclusion.map (normalizedHilbertOpen B hX hk f σ hσ H hH).hom =
        (U g).ι ≫ B.inclusion.map (picardSchemeOver B hX hk f).hom := by
      rw [← Functor.map_comp, Over.w e.inv]
      rfl
    rw [← he]
    have hW := smoothOfRelativeDimension_normalizedHilbertOpen B hX hk f σ hσ H hH
    haveI : IsIso (B.inclusion.map e.inv.left) :=
      inferInstanceAs (IsIso ((Over.forget _ ⋙ B.inclusion).mapIso e).inv)
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (genus (B.inclusion.map f)))
      hW (B.inclusion.map e.inv.left)

include σ hσ in
/-- **Each degree component of the Picard scheme is smooth of relative dimension `g`.** -/
theorem smoothOfRelativeDimension_picardSchemeDegreeComponent'
    (htrans : Translates B hX hk f σ hσ) (d : ℤ) :
    SmoothOfRelativeDimension (genus (B.inclusion.map f))
      (B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ d).hom) := by
  have h := smoothOfRelativeDimension_picardScheme' B hX hk f σ hσ htrans
  have hw : B.inclusion.map (picardSchemeDegreeComponentι B hX hk f σ hσ d).left ≫
      B.inclusion.map (picardSchemeOver B hX hk f).hom =
      B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ d).hom := by
    rw [← Functor.map_comp, Over.w]
  haveI : AlgebraicGeometry.IsOpenImmersion
      (B.inclusion.map (picardSchemeDegreeComponentι B hX hk f σ hσ d).left) := by
    rw [inclusion_map_picardSchemeDegreeComponentι]
    exact inferInstanceAs
      (AlgebraicGeometry.IsOpenImmersion ((picardScheme B hX hk f).ofRestrict _))
  rw [← hw]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (genus (B.inclusion.map f)))
    h _

end KLOS.MordellWeil.Jacobian.PicDescent

end
