module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueG1b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.SettingBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2Deg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pieces

set_option maxSynthPendingDepth 3

/-!
# Kernel of the relative Jacobian under base change

For a `Setting k U T j π` (an étale-type cover `π : T ⟶ U` of an open `U` of `ℙ¹`), this file
shows `Setting` is stable under base change to a field extension `L` (`setting_bc`), builds the
chart `chartU` over `L ⊗ k[X]_f` together with the pullback square `isPullback_chartU`, the
comparison map `mapM` between the pullback models (`mapM_cond`, `mapM_fst`, `mapM_snd`,
`mapM_comp`), and the torsion statement for the kernel (`ker_torsion_core`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2 KLOS.Descent KLOS.Ji KLOS.Ji.SettingBC

universe u

namespace KLOS.Descent.Ker

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
  (L : Type u) [Field L] [Algebra k L]

example : P1.toSpec k = Pn.toSpec k 1 := rfl

/-- `Setting` is stable under base change to `L`. -/
theorem setting_bc (h : Setting k U T j π) :
    Setting L (Bertini.baseChange (j ≫ Pn.toSpec k 1) L)
      (Bertini.baseChange (π ≫ j ≫ Pn.toSpec k 1) L) (jBC L (m := 1) j)
      (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl) := by
  have hs := settingPn_bc L (m := 1) (j := j) (π := π)
    ⟨h.isOpenImmersion, h.nonempty, h.notSurjective, h.smooth, h.projective, h.connected⟩
  exact ⟨hs.isOpenImmersion, hs.nonempty, hs.notSurjective, hs.smooth, hs.projective,
    hs.connected⟩

/-- `Spec (L ⊗ A) ⟶ U_L`: the chart of the base change `U_L`. -/
def chartU : Spec (CommRingCat.of (L ⊗[k] Localization.Away f)) ⟶
    Bertini.baseChange (j ≫ Pn.toSpec k 1) L :=
  pullback.lift (Spec.map (CommRingCat.ofHom (inclA f L)) ≫ c.ι)
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Localization.Away f).toRingHom)) (by
    rw [Category.assoc]
    have e0 : c.ι ≫ j ≫ Pn.toSpec k 1 = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f))) :=
      c.comp
    rw [e0]
    have e : CommRingCat.ofHom (algebraMap k (Localization.Away f)) ≫
          CommRingCat.ofHom (inclA f L) = CommRingCat.ofHom (algebraMap k L) ≫
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
            L →ₐ[k] L ⊗[k] Localization.Away f).toRingHom := by
      ext x
      simp [inclA, Algebra.TensorProduct.algebraMap_apply]
    rw [← Spec.map_comp, e, Spec.map_comp])

theorem chartU_fst : chartU c L ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L =
    Spec.map (CommRingCat.ofHom (inclA f L)) ≫ c.ι := pullback.lift_fst _ _ _

theorem chartU_snd : chartU c L ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Localization.Away f).toRingHom) :=
  pullback.lift_snd _ _ _

theorem isPullback_chartU :
    IsPullback (chartU c L) (Spec.map (CommRingCat.ofHom (inclA f L)))
      (Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L) c.ι := by
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Localization.Away f).toRingHom))
      (Spec.map (CommRingCat.ofHom (inclA f L))) (Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L _)
  have hK : IsPullback (Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L)
      (Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L) (j ≫ Pn.toSpec k 1) (specK L) :=
    IsPullback.of_hasPullback _ _
  have hbig : IsPullback (chartU c L ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L)
      (Spec.map (CommRingCat.ofHom (inclA f L)))
      (specK L) (c.ι ≫ j ≫ Pn.toSpec k 1) := by
    rw [chartU_snd]
    have e0 : c.ι ≫ j ≫ Pn.toSpec k 1 =
        Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f))) := c.comp
    rw [e0]; exact hQ
  exact (IsPullback.of_right (h₁₁ := chartU c L) hbig (chartU_fst c L) hK.flip)

instance isOpenImmersion_chartU : IsOpenImmersion (chartU c L) := by
  haveI := c.isOpenImmersion
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_chartU c L).flip
    inferInstance

section Core

variable [IsDomain (L ⊗[k] Localization.Away f)]

/-- The canonical map from `L ⊗[k] Localization.Away f` to its fraction field (the tensor product being assumed a domain). -/
abbrev algF : L ⊗[k] Localization.Away f →+* FractionRing (L ⊗[k] Localization.Away f) :=
  algebraMap (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))

/-- `T_L ×_{U_L} Spec Frac(L ⊗ A)` (the base change of the generic fibre). -/
abbrev PB : Scheme.{u} :=
  pullback (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl)
    (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L)

theorem mapM_cond :
    (pullback.fst _ _ ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L : PB (π := π) c L ⟶ T) ≫ π =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ((algF (f := f) L).comp (inclA f L))) ≫ c.ι := by
  have h1 : bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl ≫
      Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L =
      Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L ≫ π :=
    bcMapEq_fst L π rfl
  have h2 : pullback.fst (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl)
      (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L) ≫
      bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L :=
    pullback.condition
  calc (pullback.fst _ _ ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L : PB (π := π) c L ⟶ T) ≫ π
      = pullback.fst _ _ ≫ (Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L ≫ π) := Category.assoc _ _ _
    _ = pullback.fst _ _ ≫ (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl ≫
          Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L) := congrArg _ h1.symm
    _ = (pullback.fst _ _ ≫ bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl) ≫
          Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L := (Category.assoc _ _ _).symm
    _ = (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L) ≫
          Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L := congrArg (· ≫ _) h2
    _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫
          (chartU c L ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k 1) L) := by
        simp only [Category.assoc]
    _ = _ := by
        rw [chartU_fst, ← Category.assoc (Spec.map (CommRingCat.ofHom (algF (f := f) L))),
          ← Spec.map_comp]
        rfl

/-- `T_L ×_{U_L} Spec Frac(L ⊗ A) ⟶ T_{Frac}`. -/
def mapM : PB (π := π) c L ⟶
    relFibre c π ((algF (f := f) L).comp (inclA f L)) :=
  pullback.lift (pullback.fst _ _ ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L)
    (pullback.snd _ _) (mapM_cond c L)

theorem mapM_fst : mapM (π := π) c L ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k 1) L := pullback.lift_fst _ _ _

theorem mapM_snd : mapM (π := π) c L ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem mapM_comp :
    mapM (π := π) c L ≫ (fibreMap c π (inclA f L) (algF (f := f) L) ≫
      toBaseChange (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L)) =
    (pullback.fst _ _ : PB (π := π) c L ⟶ Bertini.baseChange (π ≫ j ≫ Pn.toSpec k 1) L) := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k L)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (mapM (π := π) c L ≫ ·) ((Category.assoc _ _ _))).trans ?_
    refine (congrArg (mapM (π := π) c L ≫ ·) (congrArg (fibreMap c π (inclA f L) (algF (f := f) L) ≫ ·)
      (toBaseChange_fst (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L)))).trans ?_
    refine (congrArg (mapM (π := π) c L ≫ ·)
      (fibreMap'_fst (c := c) (π := π) (inclA f L) (algF (f := f) L) _ rfl)).trans ?_
    exact mapM_fst c L
  · have hθ : Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[k] Localization.Away f))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Localization.Away f).toRingHom) := rfl
    have h2 : pullback.fst (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl)
        (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L) ≫
        bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L :=
      pullback.condition
    have h3 := bcMapEq_snd (k := k) L π (g := j ≫ Pn.toSpec k 1) (h' := π ≫ j ≫ Pn.toSpec k 1) rfl
    have e1 := toBaseChange_snd (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L)
    have e2 := fibreMap'_snd (c := c) (π := π) (inclA f L) (algF (f := f) L) _ rfl
    have e3 := chartU_snd c L
    calc _ = mapM (π := π) c L ≫ ((fibreMap c π (inclA f L) (algF (f := f) L) ≫
          toBaseChange (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L)) ≫
          pullback.snd _ _) := Category.assoc _ _ _
      _ = mapM (π := π) c L ≫ (fibreMap c π (inclA f L) (algF (f := f) L) ≫
          (toBaseChange (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L) ≫
          pullback.snd _ _)) := congrArg _ (Category.assoc _ _ _)
      _ = mapM (π := π) c L ≫ (fibreMap c π (inclA f L) (algF (f := f) L) ≫
          (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L _)))) :=
          congrArg _ (congrArg _ e1)
      _ = mapM (π := π) c L ≫ ((fibreMap c π (inclA f L) (algF (f := f) L) ≫ pullback.snd _ _) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L _))) := congrArg _ (Category.assoc _ _ _).symm
      _ = mapM (π := π) c L ≫ ((pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algF (f := f) L))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L _))) := congrArg _ (congrArg (· ≫ _) e2)
      _ = mapM (π := π) c L ≫ (pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L _)))) := congrArg _ (Category.assoc _ _ _)
      _ = (mapM (π := π) c L ≫ pullback.snd _ _) ≫ (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L _))) := (Category.assoc _ _ _).symm
      _ = pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L _))) := congrArg (· ≫ _) (mapM_snd c L)
      _ = pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫
          (chartU c L ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L)) :=
          congrArg _ (congrArg _ (hθ.trans e3.symm))
      _ = pullback.snd _ _ ≫ ((Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L) ≫
          Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L) := congrArg _ (Category.assoc _ _ _).symm
      _ = (pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L)) ≫
          Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L := (Category.assoc _ _ _).symm
      _ = (pullback.fst _ _ ≫ bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl) ≫
          Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L := congrArg (· ≫ _) h2.symm
      _ = pullback.fst _ _ ≫ (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl ≫
          Lefschetz.bcStruct (j ≫ Pn.toSpec k 1) L) := Category.assoc _ _ _
      _ = _ := congrArg _ h3

/-- **Kernel of `Pic T_L → Pic T_{L(X)}` is torsion** (base change of `ker_genericFibre`). -/
theorem ker_torsion_core (h : Setting k U T j π)
    (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)
    (hx : pullbackPicardHom (fibreMap c π (inclA f L) (algF (f := f) L))
      (pullbackPicardHom (toBaseChange (π := π) c L (inclA f L) (algebraMap L _)
        (incA_compat L)) x) = 0) : IsOfFinAddOrder x := by
  have h' := setting_bc (π := π) L h
  haveI := h'.isIntegral
  have hx0 : pullbackPicardHom (pullback.fst (bcMapEq (k := k) L π (g := j ≫ Pn.toSpec k 1) rfl)
      (Spec.map (CommRingCat.ofHom (algF (f := f) L)) ≫ chartU c L)) x = 0 := by
    have e := mapM_comp (π := π) c L
    have h0 : pullbackPicardHom (mapM (π := π) c L ≫ (fibreMap c π (inclA f L) (algF (f := f) L) ≫
        toBaseChange (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L))) x = 0 := by
      refine (pullbackPicardHom_comp_apply _ _ _).trans ?_
      refine (congrArg _ (pullbackPicardHom_comp_apply _ _ _)).trans ?_
      exact (congrArg _ hx).trans (map_zero _)
    exact (congrArg (fun m => pullbackPicardHom m x) e).symm.trans h0
  obtain ⟨e, he, hfac⟩ := GenericFibre.exists_iso_spec_stalk
    (U := Bertini.baseChange (j ≫ Pn.toSpec k 1) L) (CommRingCat.of (L ⊗[k] Localization.Away f))
    (chartU c L)
  exact ker_genericFibre h' x
    ((GenericFibre.pullback_eq_zero_iff_of_iso _ _ _ e hfac x).mp hx0)

end Core

end KLOS.Descent.Ker

end
