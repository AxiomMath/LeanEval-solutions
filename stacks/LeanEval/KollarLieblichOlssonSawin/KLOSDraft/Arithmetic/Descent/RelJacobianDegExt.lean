module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianStage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Pic

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degree zero descends along a field extension of the stage

If `k₁ ⊆ K` and `x₀ ∈ Pic(T_{k₁})` has image in `Pic(T_K)` of degree `0` on all fibres of
`T_{K⊗A} → Spec (K ⊗ A)`, then `x₀ ∈ stageP0 k₁`.  (Degree is invariant under extension of the base
field of the curve; connectedness of `Spec(k₁ ⊗ A)` reduces to the generic point.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2 KLOS.Descent
  KLOS.Descent.Glue KLOS.Descent.Stage KLOS.Descent.Ker

universe u

namespace KLOS.Descent.DegExt

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U} {f : k[X]}

/-- Base change along a field extension preserves and reflects degree `0`. -/
theorem picDegZero_baseFibreMap_iff (h : Setting k U T j π)
    (c : Chart (j ≫ P1.toSpec k) f) {L L' : Type u} [Field L] [Field L']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') (x : (baseFibre c π ψ).picardGroup) :
    pullbackPicardHom (baseFibreMap c π ρ hρ) x ∈ picDegZero (baseFibreπ c π ψ') ↔
      x ∈ picDegZero (baseFibreπ c π ψ) := by
  obtain ⟨c1, c2, hd⟩ := L6.curve_instances_baseFibre h c ψ
  obtain ⟨c1', c2', hd'⟩ := L6.curve_instances_baseFibre h c ψ'
  haveI := c1; haveI := c2; haveI := c1'; haveI := c2'
  letI : Algebra L L' := ρ.toAlgebra
  have hP := L6.isPullback_baseFibreMap c π ρ hρ
  rw [Pointed.mem_picDegZero_iff _ hd, Pointed.mem_picDegZero_iff _ hd']
  have key := Stacks.PicardCurve.picardDegree_schemePullbackClass_of_isPullback hP hd hd' x
  rw [Stacks.Picard.picardDegree_picardModelAddEquiv,
    Stacks.Picard.picardDegree_picardModelAddEquiv] at key
  rw [KLOS.Neron.Spec.DegConst.pullbackPicardHom_eq_schemePullbackClass]
  exact ⟨fun H => key.symm.trans H, fun H => key.trans H⟩

/-- If the image in `T_K` of `x₀ ∈ Pic T_L` has degree `0` on all fibres over `K ⊗ A`, then
`x₀ ∈ stageP0 L` (`L ⊆ K` fields, `f ≠ 0`). -/
theorem stage_degZero (h : Setting k U T j π) (c : Chart (j ≫ P1.toSpec k) f) (hf : f ≠ 0)
    (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
    [IsScalarTower k L K]
    (x₀ : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)
    (hx : pullbackPicardHom (toTL (π := π) c K)
      (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L K) x₀) ∈
        famDegZero c π (inclA f K)) : x₀ ∈ stageP0 (π := π) c L := by
  haveI := isDomain_tensor (f := f) L hf
  haveI := isDomain_tensor (f := f) K hf
  haveI : PreconnectedSpace (Spec (CommRingCat.of (L ⊗[k] Localization.Away f))) :=
    preconnected_spec_of_isDomain _
  show pullbackPicardHom (toTL (π := π) c L) x₀ ∈ famDegZero c π (inclA f L)
  refine mem_famDegZero_of_connected h c (inclA f L) _ (algF (f := f) L)
    ((algF (f := f) L).comp (inclA f L)) rfl ?_
  have hmem := mem_picDegZero_of_famDegZero' c π (inclA f K) hx (algF (f := f) K)
  have hid := pic_identity (c := c) (π := π) (L := L) (L' := K) x₀
  have hK2 : pullbackPicardHom (baseFibreMap c π (fracMap (IsScalarTower.toAlgHom k L K))
      (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L K)))
      (pullbackPicardHom (fibreMap c π (inclA f L) (algF (f := f) L))
        (pullbackPicardHom (toTL (π := π) c L) x₀)) ∈
      picDegZero (baseFibreπ c π ((algF (f := f) K).comp (inclA f K))) := by
    rw [hid]; exact hmem
  have hfin := (picDegZero_baseFibreMap_iff h c (fracMap (IsScalarTower.toAlgHom k L K))
    (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L K))
    (pullbackPicardHom (fibreMap c π (inclA f L) (algF (f := f) L))
        (pullbackPicardHom (toTL (π := π) c L) x₀))).mp hK2
  exact hfin

end KLOS.Descent.DegExt

end
