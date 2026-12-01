module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictPicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceSpecialization

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `Pic U` torsion implies `Pic U_K` torsion: auxiliary lemmas

Work in the base-change model `T_S = projectiveSpaceOver m (Spec S)`: the twisting classes
`τ_S : ℤ → Pic T_S` are natural in the base and surjective for a field `S`
(`PicardUFD.bijective_projectiveTwistClassHom`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Ji
  Stacks.SheafOfModules

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- Restriction `Pic ℙᵐ_k ⟶ Pic U` along an open immersion `U ⟶ ℙᵐ_k` is surjective. -/
theorem surjective_pullbackPicardHom_openImmersion_Pn {m : ℕ} {U : Scheme.{u}} (j : U ⟶ Pn k m)
    [IsOpenImmersion j] : Function.Surjective (pullbackPicardHom j) := by
  intro x
  let V : (Pn k m).Opens := j.opensRange
  let e : U ≅ V.toScheme := j.isoOpensRange
  have he : e.hom ≫ V.ι = j := j.isoOpensRange_hom_ι
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_ι_Pn V (pullbackPicardHom e.inv x)
  refine ⟨w, ?_⟩
  rw [← he, pullbackPicardHom_comp_apply, hw, ← pullbackPicardHom_comp_apply, e.hom_inv_id,
    pullbackPicardHom_id]
  rfl

section Main

variable {m : ℕ} {U : Scheme.{u}} (j' : U ⟶ projectiveSpaceOver m (Spec (.of k)))

/-- The inclusion `U_K ⟶ ℙᵐ_K` (base-change model) of the base change of `j' : U ⟶ ℙᵐ_k`. -/
def jT {sU : U ⟶ Spec (.of k)} (h : j' ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = sU) :
    bcK K sU ⟶ projectiveSpaceOver m (Spec (.of K)) :=
  (isPullback_projectiveSpaceOverMap m (specExt k K)).lift (pullback.fst sU (specExt k K) ≫ j')
    (pullback.snd sU (specExt k K)) (by
      rw [Category.assoc]; erw [h]; exact pullback.condition)

theorem jT_base {sU : U ⟶ Spec (.of k)}
    (h : j' ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = sU) :
    jT K j' h ≫ projectiveSpaceOverMap m (specExt k K) = pullback.fst sU (specExt k K) ≫ j' :=
  (isPullback_projectiveSpaceOverMap m (specExt k K)).lift_fst _ _ _

theorem isPullback_jT {sU : U ⟶ Spec (.of k)}
    (h : j' ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = sU) :
    IsPullback (pullback.fst sU (specExt k K)) (jT K j' h) j'
      (projectiveSpaceOverMap m (specExt k K)) := by
  have hs : jT K j' h ≫ (projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K)) =
      pullback.snd sU (specExt k K) :=
    (isPullback_projectiveSpaceOverMap m (specExt k K)).lift_snd _ _ _
  refine (IsPullback.of_right ?_ (jT_base K j' h)
    (isPullback_projectiveSpaceOverMap m (specExt k K)).flip).flip
  erw [hs, h]
  exact (IsPullback.of_hasPullback sU (specExt k K)).flip

open Stacks.PicardUFD in
/-- **`Pic U` torsion ⇒ `Pic U_K` torsion**, for an open `U ⊆ ℙᵐ_k`, `m ≥ 1`. -/
theorem picU_torsion_baseChange_aux {m : ℕ} (hm : 1 ≤ m) {U : Scheme.{u}} {j : U ⟶ Pn k m}
    [IsOpenImmersion j] (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∀ x : (bcK K (j ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x := by
  obtain ⟨ek, hek⟩ := pnIso_exists k m
  obtain ⟨eK, heK⟩ := pnIso_exists K m
  set sU := j ≫ Pn.toSpec k m with hsU
  have h : (j ≫ ek.hom) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = sU := by
    rw [Category.assoc, hek]
  intro x
  haveI : IsOpenImmersion (j ≫ ek.hom) := inferInstance
  haveI : IsOpenImmersion (jT K (j ≫ ek.hom) h) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_jT K (j ≫ ek.hom) h)
      inferInstance
  haveI : IsOpenImmersion (jT K (j ≫ ek.hom) h ≫ eK.inv) := inferInstance
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_openImmersion_Pn (jT K (j ≫ ek.hom) h ≫ eK.inv) x
  obtain ⟨d, hd⟩ := (bijective_projectiveTwistClassHom K m hm).2 (pullbackPicardHom eK.inv w)
  have h1 : pullbackPicardHom (jT K (j ≫ ek.hom) h ≫ eK.inv) w =
      pullbackPicardHom (jT K (j ≫ ek.hom) h) (pullbackPicardHom eK.inv w) :=
    pullbackPicardHom_comp_apply _ _ _
  rw [← hw, h1, ← hd, ← pullbackPicardHom_projectiveTwistClassHom m (specExt k K) d,
    ← pullbackPicardHom_comp_apply, jT_base, pullbackPicardHom_comp_apply,
    pullbackPicardHom_comp_apply]
  exact AddMonoidHom.isOfFinAddOrder _ (hPic _)

end Main

end KLOS.Descent.PnExt

end
