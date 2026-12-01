module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.FieldBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Defs
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.FieldPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Compat.FunctorToTypes

set_option maxSynthPendingDepth 3

/-!
# `Pic(C_L) → Pic_{C/K}(L)` is surjective when `C_L` has an `L`-point (point-free `C`)

Via the base change isomorphism `Pic_{C/K}|_L ≅ Pic_{C_L/L}` compatible with `toPicardFunctorHom`
(`bcIso_hom_app_toPicardFunctorHom`) and the surjectivity for the pointed curve `C_L/L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

section Transfer

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- Surjectivity of `Pic(X_T) → Pic_{X/S}(T)` is invariant under isomorphism of test schemes. -/
theorem surjective_toPicardFunctorHom_of_iso {T U : BigFppfOver B S hS} (e : T ≅ U)
    (h : Function.Surjective (toPicardFunctorHom B hX hS f U)) :
    Function.Surjective (toPicardFunctorHom B hX hS f T) := by
  intro ζ
  obtain ⟨y, hy⟩ := h ((picardFunctor B hX hS f).map e.inv.op ζ)
  refine ⟨picardMap B hX hS f e.hom y, ?_⟩
  have := toPicardFunctor_app_naturality B hX hS f e.hom y
  change (toPicardFunctor B hX hS f).app (op T) (picardMap B hX hS f e.hom y) = ζ
  rw [this]
  change (picardFunctor B hX hS f).map e.hom.op
    (toPicardFunctorHom B hX hS f U y) = ζ
  rw [hy]
  change ((picardFunctor B hX hS f).map e.inv.op ≫ (picardFunctor B hX hS f).map e.hom.op) ζ = ζ
  rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id]
  exact FunctorToTypes.map_id_apply (picardFunctor B hX hS f) ζ

end Transfer

section Field

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  {L : Type u} [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))

/-- `Spec L` over `Spec K` in the site is the image of `Spec L` over `Spec L` under `Over.map gF`. -/
def fieldObjIso : fieldObj B hk L hL ≅
    (Over.map (gF B hk hL)).obj (Over.mk (𝟙 (B.obj hL))) :=
  Over.isoMk (Iso.refl _) (by
    apply B.inclusion.map_injective
    simp
    exact inclusion_gF B hk hL)

theorem surjective_toPicardFunctorHom_of_pointed
    (τ : Spec (CommRingCat.of L) ⟶ baseChange B hX hk fb (fieldObj B hk L hL))
    (hτ : τ ≫ fieldCurve B hX hk fb L hL = 𝟙 _) :
    Function.Surjective (toPicardFunctorHom B hX hk fb (fieldObj B hk L hL)) := by
  classical
  have hσ : τ ≫ B.inclusion.map (fbF B hX hk fb hL) = 𝟙 _ := by
    rw [inclusion_fbF]; exact hτ
  let T0 : BigFppfOver B (Spec (CommRingCat.of L)) hL := Over.mk (𝟙 (B.obj hL))
  have h0 : Function.Surjective
      (toPicardFunctorHom B (contains_baseChangeF B hX hk fb hL) hL (fbF B hX hk fb hL) T0) :=
    surjective_toPicardFunctorHom B (contains_baseChangeF B hX hk fb hL) hL (fbF B hX hk fb hL)
      τ hσ
      (fun U => isIso_baseChangeProj_c_of_isCurve B (contains_baseChangeF B hX hk fb hL) hL
        (fbF B hX hk fb hL) τ hσ U) T0
  have h1 : Function.Surjective
      (toPicardFunctorHom B hX hk fb ((Over.map (gF B hk hL)).obj T0)) := by
    intro ζ
    let e := bcIso B hX (contains_baseChangeF B hX hk fb hL) hk hL fb (fbF B hX hk fb hL)
      (pF B hX hk fb hL) (gF B hk hL) (hpF B hX hk fb hL)
    obtain ⟨z, hz⟩ := h0 (e.hom.app (op T0) ζ)
    refine ⟨KLOS.MordellWeil.Jacobian.picardEquivOfIso (KLOS.MordellWeil.Jacobian.baseChangeIso B hX (contains_baseChangeF B hX hk fb hL) hk hL fb
      (fbF B hX hk fb hL) (pF B hX hk fb hL) (gF B hk hL) (hpF B hX hk fb hL) T0) z, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op T0))).injective
    rw [bcIso_hom_app_toPicardFunctorHom]
    simp only [Equiv.symm_apply_apply]
    exact hz
  exact surjective_toPicardFunctorHom_of_iso B hX hk fb (fieldObjIso B hk hL) h1

end Field

end KLOS.Neron.Spec.Pless

end
