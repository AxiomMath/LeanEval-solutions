module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueG1
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal

set_option maxSynthPendingDepth 3

/-!
# G1 for a family with a section: surjectivity of the relative Abel–Jacobi map

Part (i) of `PoincareCompat` and the section case of step G1 for the `k[X]`-chart setting
(`P1 k`, `Setting`). Over an arbitrary field extension `K/k` the base-changed total space `T_K` is
smooth, hence regular, so every line bundle on an open subscheme lifts to `T_K` (Picard group of a
locally factorial scheme surjects onto that of its open subschemes). We identify the chart part of
`T_K` with the open subscheme `T ×_U Spec(K ⊗ A) ⊂ T_K` and deduce surjectivity of `D.Φ`.

## Main results
* `KLOS.Descent.surjective_pullbackPicardHom_of_smooth` : for `X` smooth over a field and an open
  immersion `V → X`, restriction `Pic X → Pic V` is surjective.
* `KLOS.Descent.isPullback_chartToBase`, `isOpenImmersion_chartToBase` : the chart part of `T_K` is
  an open subscheme `T ×_U Spec(K ⊗ A)` of `T_K`.
* `KLOS.Descent.surjective_pullbackPicardHom_chartToBase` : lifting, part (i) of `PoincareCompat`.
* `KLOS.Descent.relJacobianK_surjective_of_section` : G1 for a family with a section over an
  algebraically closed `K`; used by `RelJacobianKer` and `GlueRestrict`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section
open Stacks.SheafOfModules TensorProduct CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
universe u
namespace KLOS.Descent

theorem surjective_pullbackPicardHom_of_smooth {K : Type u} [Field K] {X V : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [Smooth q] (i : V ⟶ X) [IsOpenImmersion i] :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom i) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  intro y
  let W : X.Opens := i.opensRange
  let e : V ≅ W.toScheme := i.isoOpensRange
  have he : e.hom ≫ W.ι = i := i.isoOpensRange_hom_ι
  obtain ⟨L, hL, hLy⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    W.toScheme.presheaf W.toScheme.ringCatIsSheaf (Stacks.SheafOfModules.pullbackPicardHom e.inv y)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible W.toScheme.sheaf.obj
      W.toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨e'⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      W L fun x _ =>
        haveI := Stacks.Chow.isRegularLocalRing_stalk_of_smooth q x
        IsRegularLocalRing.uniqueFactorizationMonoid _
  have hL'' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L' :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL'
  refine ⟨X.picardClass L' hL'', ?_⟩
  have h1 : Stacks.SheafOfModules.pullbackPicardHom W.ι (X.picardClass L' hL'') =
      Stacks.SheafOfModules.picardClass W.toScheme.presheaf W.toScheme.ringCatIsSheaf L hL :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass W.ι L' hL'').trans
      ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e'.symm⟩)
  rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, h1, hLy,
    ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
    Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

section Chart

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f : Polynomial k} (c : Chart (j ≫ P1.toSpec k) f) (K : Type u) [Field K] [Algebra k K]

/-- `T ×_U Spec(K ⊗ A) = (T ×_U Spec A) ×_k K`, the open subscheme of `T_K` over the chart. -/
theorem isPullback_chartToBase :
    IsPullback (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (inclA f K))) (by
        rw [pullback.condition]; simp) : relFibre c π (inclA f K) ⟶ pullback π c.ι)
      (chartToBase c π K) (pullback.fst π c.ι)
      (pullback.fst (π ≫ j ≫ P1.toSpec k) (specExt k K)) := by
  set A := Localization.Away f
  set φ : relFibre c π (inclA f K) ⟶ pullback π c.ι := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (inclA f K))) (by
        rw [pullback.condition]; simp) with hφ
  have hφ1 : φ ≫ pullback.fst π c.ι = pullback.fst π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) :=
    pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd π c.ι = pullback.snd π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) ≫
      Spec.map (CommRingCat.ofHom (inclA f K)) := pullback.lift_snd _ _ _
  have hY : IsPullback (pullback.fst π c.ι) (pullback.snd π c.ι) π c.ι := IsPullback.of_hasPullback _ _
  have hrel : IsPullback (pullback.fst π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι))
      (pullback.snd π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι)) π
      (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) := IsPullback.of_hasPullback _ _
  have hL : IsPullback φ (pullback.snd π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι))
      (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom (inclA f K))) :=
    IsPullback.of_right (h₁₂ := pullback.fst π c.ι) (v₁₃ := π) (h₂₂ := c.ι)
      (by rw [hφ1]; exact hrel) (by rw [hφ2]) hY
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A).toRingHom))
      (Spec.map (CommRingCat.ofHom (inclA f K))) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k K A)
  have hLQ := hL.flip.paste_horiz hQ
  have hK : IsPullback (pullback.fst (π ≫ j ≫ P1.toSpec k) (specExt k K))
      (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K)) (π ≫ j ≫ P1.toSpec k) (specExt k K) :=
    IsPullback.of_hasPullback _ _
  have hc1 : chartToBase c π K ≫ pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K) =
      pullback.snd π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A).toRingHom) :=
    pullback.lift_snd _ _ _
  have hc2 : chartToBase c π K ≫ pullback.fst (π ≫ j ≫ P1.toSpec k) (specExt k K) =
      pullback.fst π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) :=
    pullback.lift_fst _ _ _
  have hc3 : pullback.fst π c.ι ≫ π ≫ j ≫ P1.toSpec k =
      pullback.snd π c.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← Category.assoc, hY.w, Category.assoc, c.comp]
  have hbig : IsPullback (chartToBase c π K ≫ pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K))
      φ (specExt k K) (pullback.fst π c.ι ≫ π ≫ j ≫ P1.toSpec k) := by
    rw [hc1, hc3]; exact hLQ
  exact (IsPullback.of_right (h₁₁ := chartToBase c π K) hbig (by rw [hc2, hφ1]) hK.flip).flip

instance isOpenImmersion_chartToBase : IsOpenImmersion (chartToBase c π K) := by
  haveI := c.isOpenImmersion
  have h := isPullback_chartToBase c K (π := π)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h inferInstance

/-- **Lifting, part (i) of `PoincareCompat`:** every class on the chart part of `T_K` is the
restriction of a class on the smooth (hence regular) `T_K`. -/
theorem surjective_pullbackPicardHom_chartToBase (h : Setting k U T j π) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom (chartToBase c π K)) := by
  haveI := h.smooth
  haveI := h.isOpenImmersion
  haveI : Smooth (π ≫ j ≫ P1.toSpec k) := h.smooth_toSpec
  haveI : Smooth (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K)) := inferInstance
  exact surjective_pullbackPicardHom_of_smooth
    (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K)) (chartToBase c π K)

variable {h : Setting k U T j π} {c : Chart (j ≫ P1.toSpec k) f} (R : RelJacobian h c)

/-- **G1 for a family with a section.** (`PB` rigidified: `hPB`, kept for the record; the proof only
uses (i'), (ii).) -/
theorem relJacobianK_surjective_of_section [IsAlgClosed K] (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U)
    (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup)
    (_hPB : pullbackPicardHom (rigidMap (c := c) σ hσ R.J) PB = 0)
    (D : RelJacobianK h c R K) (hP : D.PoincareCompat R PB) : Function.Surjective D.Φ := by
  obtain ⟨hmem, hinv⟩ := hP
  intro y
  obtain ⟨x, hx⟩ := surjective_pullbackPicardHom_chartToBase c K h
    (pullbackPicardHom (clsMapG (c := c) R.J (inclA f K) y) PB)
  exact ⟨Multiplicative.ofAdd ⟨x, hmem y x hx⟩, hinv ⟨x, hmem y x hx⟩ y hx⟩

end Chart

end KLOS.Descent
end
