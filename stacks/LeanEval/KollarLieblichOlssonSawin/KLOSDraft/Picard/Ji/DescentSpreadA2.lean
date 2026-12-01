module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA2b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

set_option maxSynthPendingDepth 3

/-!
# (A2) Descent of properties from `X = X₀ ⊗_{k₀} k` to `X₀` along a field extension

All three are descent along the faithfully flat, quasi-compact `X ⟶ X₀` (base change of
`Spec k ⟶ Spec k₀`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

section Descent

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X₀ X : Scheme.{u}}
  {f₀ : X₀ ⟶ Spec (.of k₀)} {f : X ⟶ Spec (.of k)} (g : X ⟶ X₀)
  (h : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))

include h in
/-- Integrality descends along a field extension (`X₀` locally of finite type over `k₀`). -/
theorem isIntegral_of_isPullback_fieldExtension [LocallyOfFiniteType f₀] [IsIntegral X] :
    IsIntegral X₀ := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) := inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) := inferInstance
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have hs : Function.Surjective g.base := g.surjective
  have : Nonempty X₀ := (Nonempty.map g.base inferInstance)
  have : IrreducibleSpace X₀ := hs.irreducibleSpace g.base.hom.continuous
  have : IsReduced X₀ := isReduced_of_flat_of_surjective g
  exact isIntegral_of_irreducibleSpace_of_isReduced X₀

include h in
/-- Normality descends along a field extension. -/
theorem isNormalScheme_of_isPullback_fieldExtension [LocallyOfFiniteType f₀]
    (hX : IsNormalScheme X) : IsNormalScheme X₀ := by
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have hN := isNormal_of_isNormalScheme hX
  have : IsNormal X₀ := isNormal_of_forall_exists_flat fun x => by
    obtain ⟨y, rfl⟩ := g.surjective x
    exact ⟨X, g, inferInstance, hN, y, rfl⟩
  exact isNormalScheme_of_isNormal X₀

include h in
/-- Geometric irreducibility descends along a field extension. -/
theorem geometricallyIrreducible_of_isPullback_fieldExtension [LocallyOfFiniteType f₀]
    [GeometricallyIrreducible f] : GeometricallyIrreducible f₀ := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd hY
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k₀ K k)
  letI : Field (TensorProduct k₀ K k ⧸ m) := Ideal.Quotient.field m
  exact irreducibleSpace_of_common_extension g h fst snd hY
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom)
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
    (by ext x; simp [Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap])

end Descent

end KLOS.Ji

end
