module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtSetAux

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `SettingPn` is stable under the base change `k ⊆ K`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
variable {U T : Scheme.{u}} {m : ℕ}

/-- **`SettingPn` is stable under base change**: `U_K` embeds as an open subscheme of `ℙᵐ_K`
(a nonempty proper one) and `T_K ⟶ U_K` is again smooth projective of relative dimension one with
geometrically connected fibres. -/
theorem settingPn_bc_exists {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π) :
    ∃ jK : bcK K (j ≫ Pn.toSpec k m) ⟶ Pn K m,
      SettingPn K m (bcK K (j ≫ Pn.toSpec k m)) (bcK K (π ≫ j ≫ Pn.toSpec k m)) jK
        (bcMap K π rfl) := by
  haveI := h.isOpenImmersion
  refine ⟨jLift K j ≫ (pnIso K m).inv, ?_⟩
  have hP := isPullback_jLift K j
  have hsur : Surjective (projectiveSpaceOverMap m (specExt k K)) := by
    have hf : Surjective (specExt k K) :=
      ⟨Function.surjective_to_subsingleton (α := Spec (.of K)) (β := Spec (.of k)) _⟩
    exact MorphismProperty.of_isPullback (isPullback_projectiveSpaceOverMap m (specExt k K)).flip hf
  haveI : IsOpenImmersion (jLift K j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP.flip inferInstance
  have hfam := (h.fam).of_isPullback (isPullback_bcMap (k := k) K π (sY := j ≫ Pn.toSpec k m) (sX := π ≫ j ≫ Pn.toSpec k m) rfl)
  refine ⟨inferInstance, ?_, ?_, hfam.smooth, hfam.projective, hfam.connected⟩
  · obtain ⟨u⟩ := h.nonempty
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j ≫ Pn.toSpec k m)
      (g := specExt k K) u (Classical.arbitrary (Spec (.of K))) (Subsingleton.elim _ _)
    exact ⟨z⟩
  · intro hs
    apply h.notSurjective
    intro p
    obtain ⟨y, hy⟩ := hsur.surj ((pnIso k m).hom p)
    obtain ⟨w, hw⟩ := hs ((pnIso K m).inv y)
    have h1 : jLift K j w = y := by
      have := congrArg (pnIso K m).hom hw
      simpa [Scheme.Hom.comp_apply] using this
    refine ⟨pullback.fst (j ≫ Pn.toSpec k m) (specExt k K) w, ?_⟩
    have h2 : (pnIso k m).hom (j (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K) w)) =
        (pnIso k m).hom p := by
      rw [← hy, ← h1]
      have := congrArg (fun f => f w) (jLift_fst K j)
      simpa [Scheme.Hom.comp_apply] using this.symm
    simpa using congrArg (pnIso k m).inv h2

end KLOS.Descent.PnExt

end
