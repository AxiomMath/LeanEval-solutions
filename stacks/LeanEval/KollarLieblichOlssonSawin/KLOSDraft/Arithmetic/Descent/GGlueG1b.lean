module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueG1
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal

set_option maxSynthPendingDepth 3

/-!
# G1 for a family with a section (general base curve version)

The `GSetting` version of `GlueG1b`: the base `Cb` is an arbitrary `k`-scheme with chart ring `Ab`
(`IsGBase`) rather than `P1 k`. We prove that restriction of Picard groups to an open subscheme of
a smooth scheme over a field is surjective, identify the chart part of `T_K` with an open
subscheme of `T_K`, and deduce surjectivity of the relative Abel–Jacobi map `D.Φ` for a family
with a section.

## Main results
* `KLOS.Descent.G.surjective_pullbackPicardHom_of_smooth` : `Pic X → Pic V` is surjective for an
  open immersion `V → X` and `X` smooth over a field.
* `KLOS.Descent.G.isPullback_chartToBase`, `isOpenImmersion_chartToBase` : the chart part of `T_K`
  is the open subscheme `T ×_U Spec(K ⊗ A)`.
* `KLOS.Descent.G.surjective_pullbackPicardHom_chartToBase` : lifting, part (i) of
  `PoincareCompat`.
* `KLOS.Descent.G.relJacobianK_surjective_of_section` : G1 for a family with a section over an
  algebraically closed `K`; used in `GGlueFinal` (step 3 of `BLUEPRINT-LangNeron.md`, via
  `G.Glue.exists_shiodaTate_data`).

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section
open Stacks.SheafOfModules TensorProduct CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Neron.Spec.G.R2
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)
open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u
namespace KLOS.Descent.G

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

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab) (K : Type u) [Field K] [Algebra k K]

/-- `T ×_U Spec(K ⊗ A) = (T ×_U Spec A) ×_k K`, the open subscheme of `T_K` over the chart. -/
theorem isPullback_chartToBase :
    IsPullback (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K))) (by
        rw [pullback.condition]; simp) : relFibre c π (inclA (k := k) Ab K) ⟶ pullback π c.ι)
      (chartToBase c π K) (pullback.fst π c.ι)
      (pullback.fst (π ≫ j ≫ cb) (specExt k K)) := by
  set φ : relFibre c π (inclA (k := k) Ab K) ⟶ pullback π c.ι := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K))) (by
        rw [pullback.condition]; simp) with hφ
  have hφ1 : φ ≫ pullback.fst π c.ι = pullback.fst π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) :=
    pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd π c.ι = pullback.snd π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) ≫
      Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) := pullback.lift_snd _ _ _
  have hY : IsPullback (pullback.fst π c.ι) (pullback.snd π c.ι) π c.ι := IsPullback.of_hasPullback _ _
  have hrel : IsPullback (pullback.fst π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι))
      (pullback.snd π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι)) π
      (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) := IsPullback.of_hasPullback _ _
  have hL : IsPullback φ (pullback.snd π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι))
      (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K))) :=
    IsPullback.of_right (h₁₂ := pullback.fst π c.ι) (v₁₃ := π) (h₂₂ := c.ι)
      (by rw [hφ1]; exact hrel) (by rw [hφ2]) hY
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] Ab).toRingHom))
      (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K))) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k Ab))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k K Ab)
  have hLQ := hL.flip.paste_horiz hQ
  have hK : IsPullback (pullback.fst (π ≫ j ≫ cb) (specExt k K))
      (pullback.snd (π ≫ j ≫ cb) (specExt k K)) (π ≫ j ≫ cb) (specExt k K) :=
    IsPullback.of_hasPullback _ _
  have hc1 : chartToBase c π K ≫ pullback.snd (π ≫ j ≫ cb) (specExt k K) =
      pullback.snd π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] Ab).toRingHom) :=
    pullback.lift_snd _ _ _
  have hc2 : chartToBase c π K ≫ pullback.fst (π ≫ j ≫ cb) (specExt k K) =
      pullback.fst π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) :=
    pullback.lift_fst _ _ _
  have hc3 : pullback.fst π c.ι ≫ π ≫ j ≫ cb =
      pullback.snd π c.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ab)) := by
    rw [← Category.assoc, hY.w, Category.assoc, c.comp]
  have hbig : IsPullback (chartToBase c π K ≫ pullback.snd (π ≫ j ≫ cb) (specExt k K))
      φ (specExt k K) (pullback.fst π c.ι ≫ π ≫ j ≫ cb) := by
    rw [hc1, hc3]; exact hLQ
  exact (IsPullback.of_right (h₁₁ := chartToBase c π K) hbig (by rw [hc2, hφ1]) hK.flip).flip

instance isOpenImmersion_chartToBase : IsOpenImmersion (chartToBase c π K) := by
  haveI := c.isOpenImmersion
  have h := isPullback_chartToBase c K (π := π)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h inferInstance

/-- **Lifting, part (i) of `PoincareCompat`:** every class on the chart part of `T_K` is the
restriction of a class on the smooth (hence regular) `T_K`. -/
theorem surjective_pullbackPicardHom_chartToBase (h : GSetting k Cb U T cb j π) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom (chartToBase c π K)) := by
  haveI := h.smooth
  haveI := h.isOpenImmersion
  haveI : Smooth (π ≫ j ≫ cb) := h.smooth_toSpec
  haveI : Smooth (pullback.snd (π ≫ j ≫ cb) (specExt k K)) := inferInstance
  exact surjective_pullbackPicardHom_of_smooth
    (pullback.snd (π ≫ j ≫ cb) (specExt k K)) (chartToBase c π K)

variable {h : GSetting k Cb U T cb j π} {c : Chart (j ≫ cb) Ab} {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- **G1 for a family with a section.** -/
theorem relJacobianK_surjective_of_section [IsAlgClosed K] (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U)
    (D : RelJacobianK h c J K) (hP : D.PoincareCompat σ hσ) : Function.Surjective D.Φ := by
  obtain ⟨PB, -, hmem, hinv⟩ := hP
  intro y
  obtain ⟨x, hx⟩ := surjective_pullbackPicardHom_chartToBase c K h
    (pullbackPicardHom (clsMapG (c := c) J (inclA (k := k) Ab K) y) PB)
  exact ⟨Multiplicative.ofAdd ⟨x, hmem y x hx⟩, hinv ⟨x, hmem y x hx⟩ y hx⟩

end Chart

end KLOS.Descent.G
end
