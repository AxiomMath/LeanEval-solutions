module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BCFacts

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
end Ext

end KLOS.Ji

end
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji

namespace Ext

section BCFacts2

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {m : ℕ}
variable {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U}

/-- **`SettingPn` is stable under base change** (`U_K ⊆ ℙᵐ_K` is open, nonempty, not everything;
`T_K → U_K` is smooth projective of relative dimension one; the geometric fibres of `π_K` are
fibres of `π`). -/
theorem settingPn_bc (hS : SettingPn k m U T j π) :
    SettingPn K m (Bertini.baseChange (j ≫ Pn.toSpec k m) K)
      (Bertini.baseChange (π ≫ j ≫ Pn.toSpec k m) K) (jBC K j)
      (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) := by
  have hP := isPullback_projectiveSpaceOverMap m (specK (k := k) K)
  have hpb : IsPullback (jBC K j ≫ (pnIso K m).hom)
      (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) (projectiveSpaceOverMap m (specK (k := k) K))
      (j ≫ (pnIso k m).hom) := by
    rw [jBC_comp_pnIso]
    refine KLOS.Ji.BC.isPullback_of_lift hP (j ≫ (pnIso k m).hom) ?_ (hP.lift_fst _ _ _)
      (hP.lift_snd _ _ _)
    rw [Category.assoc]; erw [pnIso_hom_fst]
  have hπ := isPullback_bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  haveI := hS.isOpenImmersion
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsOpenImmersion (jBC K j ≫ (pnIso K m).hom) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
    have h2 : IsOpenImmersion ((jBC K j ≫ (pnIso K m).hom) ≫ (pnIso K m).inv) := inferInstance
    simpa using h2
  · obtain ⟨u⟩ := hS.nonempty
    have hs : Function.Surjective (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback (IsPullback.of_hasPullback _ _)
        (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K)).surj
    obtain ⟨y, _⟩ := hs u
    exact ⟨y⟩
  · intro hsurj
    apply hS.notSurjective
    have hs : Function.Surjective (jBC K j ≫ (pnIso K m).hom) := by
      intro y
      obtain ⟨z, hz⟩ := hsurj ((pnIso K m).inv y)
      exact ⟨z, by simp [hz]⟩
    have hpm : Function.Surjective (projectiveSpaceOverMap m (specK (k := k) K)) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback hP
        (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K)).surj
    intro x
    obtain ⟨w, hw⟩ := hpm ((pnIso k m).hom x)
    obtain ⟨z, hz⟩ := hs w
    refine ⟨Lefschetz.bcProj (j ≫ Pn.toSpec k m) K z, ?_⟩
    have h3 : ((jBC K j ≫ (pnIso K m).hom) ≫ projectiveSpaceOverMap m (specK (k := k) K)) z =
        (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K ≫ j ≫ (pnIso k m).hom) z := by rw [hpb.w]
    rw [Scheme.Hom.comp_apply, hz, hw] at h3
    simp only [Scheme.Hom.comp_apply] at h3
    have := congrArg (pnIso k m).inv h3
    simpa using this.symm
  · haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hπ.flip hS.smooth
  · exact KLOS.Ji.BC.isProjectiveMorphism_of_isPullback hπ.flip hS.projective
  · exact KLOS.Ji.BC.geomConnectedFibres_of_isPullback hπ.flip hS.connected

/-- `j_K : U_K ⟶ ℙᵐ_K` is an open immersion (base change of the open immersion `j`). -/
theorem isOpenImmersion_jBC (hS : SettingPn k m U T j π) : IsOpenImmersion (jBC K j) := by
  haveI := hS.isOpenImmersion
  have hA : IsPullback (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K)
      (Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K)
      ((j ≫ (pnIso k m).hom) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) (specK K) := by
    rw [Category.assoc, pnIso_hom_fst]
    exact IsPullback.of_hasPullback (j ≫ Pn.toSpec k m) (specK K)
  haveI : IsOpenImmersion ((isPullback_projectiveSpaceOverMap m (specK K)).lift
      (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K ≫ j ≫ (pnIso k m).hom)
      (Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K) (by
        rw [Category.assoc, Category.assoc]
        erw [pnIso_hom_fst]
        exact pullback.condition)) :=
    BC.isOpenImmersion_lift_of_isPullback (specK K) _ _ _
      (isPullback_projectiveSpaceOverMap m (specK K)) (j ≫ (pnIso k m).hom) _ _ hA _
      ((isPullback_projectiveSpaceOverMap m (specK K)).lift_fst _ _ _)
      ((isPullback_projectiveSpaceOverMap m (specK K)).lift_snd _ _ _)
  unfold jBC
  infer_instance

/-- **`Pic U_K` is torsion if `Pic U` is**, for `U ⊆ ℙᵐ` open: `Pic U = ℤ/(degrees of the
divisorial components of `ℙᵐ ∖ U`)` is torsion iff the complement contains a divisor, which is
preserved by `K`. -/
theorem picardGroup_torsion_bc (hS : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∀ x : (Bertini.baseChange (j ≫ Pn.toSpec k m) K).picardGroup, IsOfFinAddOrder x := by
  haveI := isOpenImmersion_jBC K hS
  refine BC.isOfFinAddOrder_picardGroup_of_openImmersion_Pn (specK K) j hPic (jBC K j)
    (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) ?_
  rw [← Category.assoc, jBC_comp_pnIso]
  exact (isPullback_projectiveSpaceOverMap m (specK K)).lift_fst _ _ _

/-- **`SpecKerTorsionK` is `SpecKerTorsion` of the base-changed family**: `T_{u,K} ≅ (T_K)_{u_K}`
(fibres commute with base change), compatibly with the inclusions in `T_K`. -/
theorem specKerTorsion_bc (u : RatPt (j ≫ Pn.toSpec k m))
    (hu : KLOS.Descent.SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K) :
    SpecKerTorsion (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) (uBC K j u).1 := by
  obtain ⟨u0, hu0⟩ := u
  intro x hx
  have hcond : KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K ≫
      bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl =
      pullback.snd (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) ≫ (uBC K j ⟨u0, hu0⟩).1 := by
    have h1 : KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K ≫
        Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K =
        pullback.fst _ _ ≫ fibreι π u0 := pullback.lift_fst _ _ _
    have h2 : KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K ≫
        Lefschetz.bcStruct (π ≫ j ≫ Pn.toSpec k m) K =
        pullback.snd (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) :=
      pullback.lift_snd _ _ _
    have h3 : pullback.fst (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) ≫
        KLOS.Neron.Spec.fibreStructure π u0 =
        pullback.snd (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) ≫
          KLOS.Descent.specExt k K := pullback.condition
    have hπ : pullback.fst π u0 ≫ π = pullback.snd π u0 ≫ u0 := pullback.condition
    refine pullback.hom_ext ?_ ?_
    · show _ ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K = _ ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K
      calc (KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K ≫
            bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) ≫
            Lefschetz.bcProj (j ≫ Pn.toSpec k m) K
          = (KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K ≫
              Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K) ≫ π := by
            erw [Category.assoc, bcMapEq_fst, ← Category.assoc]
        _ = pullback.fst (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) ≫
              (pullback.snd π u0 ≫ u0) := by rw [h1, Category.assoc]; exact congrArg _ hπ
        _ = (pullback.snd (KLOS.Neron.Spec.fibreStructure π u0) (KLOS.Descent.specExt k K) ≫
              KLOS.Descent.specExt k K) ≫ u0 := by
            rw [← h3, Category.assoc]; rfl
        _ = _ := by rw [Category.assoc, Category.assoc]; erw [uBC_bcProj]; rfl
    · show _ ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K = _ ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K
      erw [Category.assoc, bcMapEq_snd, h2, Category.assoc]
      have : (uBC K j ⟨u0, hu0⟩).1 ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K = 𝟙 _ := by
        rw [← jBC_toSpec]; exact (uBC K j ⟨u0, hu0⟩).2
      rw [this, Category.comp_id]
  apply hu x
  have hlf := pullback.lift_fst (KLOS.Descent.fibreKι (j ≫ Pn.toSpec k m) π u0 hu0 K) _ hcond
  erw [← hlf, Stacks.SheafOfModules.pullbackPicardHom_comp_apply]
  erw [hx, map_zero]

end BCFacts2

section FibreLift

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {m : ℕ}

/-- **The factorisation of the good fibre through `Z` persists after base change**: if the fibre
`T_u` maps into `Z` over `X`, then the fibre `(T_K)_{u_K}` maps into `Z_K` over `X_K`. -/
theorem exists_fibre_lift_bc {X X' U T Z : Scheme.{u}} {f : X ⟶ Spec (.of k)} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X') (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (ι : Z ⟶ X)
    (hcont : ∃ g : fibre π u.1 ⟶ Z, g ≫ ι = fibreι π u.1 ≫ ιT ≫ p) :
    ∃ gK : fibre (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) (uBC K j u).1 ⟶
        Bertini.baseChange (ι ≫ f) K,
      gK ≫ Lefschetz.bcMap (f := f) K ι =
        fibreι (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) (uBC K j u).1 ≫
          bcMapEq K ιT (bc_hh hq j π ιT hcomm) ≫ Lefschetz.bcMap (f := f) K p := by
  obtain ⟨g, hg⟩ := hcont
  have hA1 := bcMapEq_fst (k := k) K ιT (bc_hh hq j π ιT hcomm)
  have hA2 := bcMapEq_snd (k := k) K ιT (bc_hh hq j π ιT hcomm)
  have hB1 := bcMapEq_fst (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  have hB2 := bcMapEq_snd (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  have hC1 : Lefschetz.bcMap (f := f) K p ≫ Lefschetz.bcProj f K =
      Lefschetz.bcProj (p ≫ f) K ≫ p := bcMapEq_fst (k := k) K p (g := f) (h' := p ≫ f) rfl
  have hC2 : Lefschetz.bcMap (f := f) K p ≫ Lefschetz.bcStruct f K =
      Lefschetz.bcStruct (p ≫ f) K := bcMapEq_snd (k := k) K p (g := f) (h' := p ≫ f) rfl
  have hh := bc_hh hq j π ιT hcomm
  generalize bcMapEq (k := k) K ιT (bc_hh hq j π ιT hcomm) = A at hA1 hA2 ⊢
  generalize bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl = B at hB1 hB2 ⊢
  have hu1 := uBC_bcProj K j u
  have hu2 := (uBC K j u).2
  have hF : pullback.fst B (uBC K j u).1 ≫ B = pullback.snd B (uBC K j u).1 ≫ (uBC K j u).1 :=
    pullback.condition
  have hG : fibreι π u.1 ≫ π = pullback.snd π u.1 ≫ u.1 := pullback.condition
  have hcond1 : (pullback.fst B (uBC K j u).1 ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K) ≫ π =
      (pullback.snd B (uBC K j u).1 ≫ specK K) ≫ u.1 :=
    calc _ = pullback.fst B (uBC K j u).1 ≫ (Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K ≫ π) :=
          Category.assoc _ _ _
      _ = pullback.fst B (uBC K j u).1 ≫ (B ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) := by
          rw [hB1]
      _ = (pullback.fst B (uBC K j u).1 ≫ B) ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K :=
          (Category.assoc _ _ _).symm
      _ = (pullback.snd B (uBC K j u).1 ≫ (uBC K j u).1) ≫
            Lefschetz.bcProj (j ≫ Pn.toSpec k m) K := by rw [hF]
      _ = pullback.snd B (uBC K j u).1 ≫ ((uBC K j u).1 ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) :=
          Category.assoc _ _ _
      _ = pullback.snd B (uBC K j u).1 ≫ (specK K ≫ u.1) := by rw [hu1]
      _ = _ := (Category.assoc _ _ _).symm
  let r : pullback B (uBC K j u).1 ⟶ fibre π u.1 :=
    pullback.lift (pullback.fst B (uBC K j u).1 ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K)
      (pullback.snd B (uBC K j u).1 ≫ specK K) hcond1
  have hr1 : r ≫ fibreι π u.1 =
      pullback.fst B (uBC K j u).1 ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K :=
    pullback.lift_fst _ _ _
  have hr2 : r ≫ pullback.snd π u.1 = pullback.snd B (uBC K j u).1 ≫ specK K :=
    pullback.lift_snd _ _ _
  have key : fibreι π u.1 ≫ ιT ≫ p ≫ f = pullback.snd π u.1 := by
    rw [hh]
    have e1 : fibreι π u.1 ≫ π ≫ j ≫ Pn.toSpec k m = (fibreι π u.1 ≫ π) ≫ j ≫ Pn.toSpec k m :=
      (Category.assoc _ _ _).symm
    have e2 : (pullback.snd π u.1 ≫ u.1) ≫ j ≫ Pn.toSpec k m =
        pullback.snd π u.1 ≫ (u.1 ≫ j ≫ Pn.toSpec k m) := Category.assoc _ _ _
    refine e1.trans ((congrArg (fun x => x ≫ j ≫ Pn.toSpec k m) hG).trans (e2.trans ?_))
    rw [u.2, Category.comp_id]
  have hcond2 : (r ≫ g) ≫ (ι ≫ f) = pullback.snd B (uBC K j u).1 ≫ specK K :=
    calc _ = r ≫ ((g ≫ ι) ≫ f) := by simp only [Category.assoc]
      _ = r ≫ ((fibreι π u.1 ≫ ιT ≫ p) ≫ f) := by rw [hg]
      _ = r ≫ (fibreι π u.1 ≫ ιT ≫ p ≫ f) := by simp only [Category.assoc]
      _ = r ≫ pullback.snd π u.1 := by rw [key]
      _ = _ := hr2
  refine ⟨pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2, ?_⟩
  have hZ1 : Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcProj f K =
      Lefschetz.bcProj (ι ≫ f) K ≫ ι := bcMapEq_fst (k := k) K ι (g := f) (h' := ι ≫ f) rfl
  have hZ2 : Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcStruct f K =
      Lefschetz.bcStruct (ι ≫ f) K := bcMapEq_snd (k := k) K ι (g := f) (h' := ι ≫ f) rfl
  have hl1 : pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
      Lefschetz.bcProj (ι ≫ f) K = r ≫ g := pullback.lift_fst _ _ _
  have hl2 : pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
      Lefschetz.bcStruct (ι ≫ f) K = pullback.snd B (uBC K j u).1 := pullback.lift_snd _ _ _
  have hs : (uBC K j u).1 ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K = 𝟙 _ := by
    rw [← jBC_toSpec]; exact hu2
  refine pullback.hom_ext ?_ ?_
  · show _ ≫ Lefschetz.bcProj f K = _ ≫ Lefschetz.bcProj f K
    calc _ = pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
            (Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcProj f K) := Category.assoc _ _ _
      _ = pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
            (Lefschetz.bcProj (ι ≫ f) K ≫ ι) := by rw [hZ1]
      _ = (r ≫ g) ≫ ι := (Category.assoc _ _ _).symm.trans (congrArg (fun x => x ≫ ι) hl1)
      _ = (r ≫ fibreι π u.1) ≫ ιT ≫ p := by rw [Category.assoc, hg, Category.assoc]
      _ = (pullback.fst B (uBC K j u).1 ≫ Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K) ≫ ιT ≫ p := by
          rw [hr1]
      _ = pullback.fst B (uBC K j u).1 ≫ ((Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K ≫ ιT) ≫ p) := by
          simp only [Category.assoc]
      _ = pullback.fst B (uBC K j u).1 ≫ ((A ≫ Lefschetz.bcProj (p ≫ f) K) ≫ p) := by rw [hA1]
      _ = pullback.fst B (uBC K j u).1 ≫ (A ≫ (Lefschetz.bcProj (p ≫ f) K ≫ p)) := by
          simp only [Category.assoc]
      _ = pullback.fst B (uBC K j u).1 ≫ (A ≫ (Lefschetz.bcMap (f := f) K p ≫
            Lefschetz.bcProj f K)) := by rw [hC1]
      _ = _ := by simp only [Category.assoc]; rfl
  · show _ ≫ Lefschetz.bcStruct f K = _ ≫ Lefschetz.bcStruct f K
    calc _ = pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
            (Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcStruct f K) := Category.assoc _ _ _
      _ = pullback.lift (r ≫ g) (pullback.snd B (uBC K j u).1) hcond2 ≫
            Lefschetz.bcStruct (ι ≫ f) K := by rw [hZ2]
      _ = pullback.snd B (uBC K j u).1 := hl2
      _ = pullback.snd B (uBC K j u).1 ≫ ((uBC K j u).1 ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K) := by
          rw [hs, Category.comp_id]
      _ = (pullback.snd B (uBC K j u).1 ≫ (uBC K j u).1) ≫
            Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K := (Category.assoc _ _ _).symm
      _ = (pullback.fst B (uBC K j u).1 ≫ B) ≫ Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K := by
          rw [hF]
      _ = pullback.fst B (uBC K j u).1 ≫ Lefschetz.bcStruct (π ≫ j ≫ Pn.toSpec k m) K := by
          rw [Category.assoc, hB2]
      _ = pullback.fst B (uBC K j u).1 ≫ (A ≫ Lefschetz.bcStruct (p ≫ f) K) := by rw [hA2]
      _ = pullback.fst B (uBC K j u).1 ≫ (A ≫ (Lefschetz.bcMap (f := f) K p ≫
            Lefschetz.bcStruct f K)) := by rw [hC2]
      _ = _ := by simp only [Category.assoc]; rfl

end FibreLift

section BCFacts3

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **Divisors pull back along `X_K → X`**: a finitely supported divisor `H` of the class of `L`
that misses the generic point of the closed subvariety `Z` pulls back (flat pull-back of Weil
divisors; the pull-back of a prime divisor is reduced in characteristic `0`) to a finitely
supported divisor `H_K` of the class of `L_K` missing the generic point of `Z_K`. -/
theorem exists_bcDiv [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral (Bertini.baseChange f K)] [IsLocallyNoetherian (Bertini.baseChange f K)]
    (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (H : Div X) (hH : HasDivClass L H) (hHfin : H.IsFin) {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IrreducibleSpace Z] [IrreducibleSpace (Bertini.baseChange (ι ≫ f) K)]
    (hξH : ι (genericPoint Z) ∉ H.supp) :
    ∃ HK : Div (Bertini.baseChange f K), HasDivClass (Lefschetz.bcModule f K L) HK ∧ HK.IsFin ∧
      Lefschetz.bcMap (f := f) K ι (genericPoint (Bertini.baseChange (ι ≫ f) K)) ∉ HK.supp := by
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace (Bertini.baseChange f K) :=
    QuasiCompact.compactSpace_of_compactSpace (Lefschetz.bcProj f K)
  obtain ⟨D, hD, hfin, hp⟩ := BC.exists_hasDivClass_isFin_notMem_supp
    (Lefschetz.bcModule f K L)
    (Lefschetz.bcMap (f := f) K ι (genericPoint (Bertini.baseChange (ι ≫ f) K)))
  exact ⟨D, hD, hfin, hp⟩

/-- **Codimension-one points of `Z_K` map to regular points of `X_K`** when the codimension-one
points of `Z` map to regular points of `X`: a codimension-one point `w` of `Z_K` lies over a point
`z` of `Z` of codimension `≤ 1`; `ι z` is regular in `X` (either by hypothesis, or because it has
codimension one in the normal scheme `X`, `dim X = dim Z + 1`), and regularity ascends to `X_K`
(`isRegularLocalRing_stalk_bc`). -/
theorem isRegPt_bcMap_codimOne [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
    (hX : NPVar X k f) {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z]
    [IsLocallyNoetherian Z]
    (hZ : NPVar Z k (ι ≫ f)) (hdim : topologicalKrullDim X = topologicalKrullDim Z + 1)
    (hRegZ : ∀ w : CodimOne Z, IsRegPt (ι w.1)) (w : CodimOne (Bertini.baseChange (ι ≫ f) K)) :
    IsRegPt (Lefschetz.bcMap (f := f) K ι w.1) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := hX.isProper.toLocallyOfFiniteType
  haveI : Flat (Lefschetz.bcProj (ι ≫ f) K) := inferInstance
  set z := Lefschetz.bcProj (ι ≫ f) K w.1 with hzdef
  have hproj : Lefschetz.bcProj f K (Lefschetz.bcMap (f := f) K ι w.1) = ι z := by
    have := pullback.lift_fst (pullback.fst (ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ ι)
      (pullback.snd (ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (by rw [Category.assoc, pullback.condition])
    exact congrArg (fun g => g w.1) this
  have hz1 : coheight z ≤ 1 := (BC.coheight_map_le_of_flat _ w.1).trans w.2.le
  have hreg : IsRegPt (ι z) := by
    rcases hz1.lt_or_eq with h0 | h1
    · have h0' : coheight z = 0 := ENat.lt_one_iff_eq_zero.mp h0
      obtain ⟨n, hn⟩ := hZ.exists_dim
      exact isRegPt_of_coheight_le_one
        (BC.coheight_closedImmersion_genericPoint (f := f) ι hn hdim z h0').le
    · exact hRegZ ⟨z, h1⟩
  exact isRegularLocalRing_stalk_bc K hX _ (hproj ▸ hreg)

end BCFacts3

section MainExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
variable {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} {σ : Fin (m + 1) → Γ(L, ⊤)} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- **`lefschetzGood_of_goodFibre` over an extension `K ⊇ k`** (Ji's argument run for the base
changed data).  The data `(X', p, q, T → U, ι_T, u, Z)` are over `k`; `u` is a `k`-rational point
with `SpecKerTorsionK` (kernel of `Pic T_K → Pic T_{u,K}` torsion).  Conclusion: `Z_K ⊆ X_K` is
`LefschetzGood`.  Compared with `lefschetzGood_of_goodFibre`:
* no finite generation of `k`;
* `hCart` is replaced by the geometric condition `hRegZ` (the codimension-one points of `Z` map to
  regular points of `X`), which survives base change (UFD-ness of local rings does not);
* `hirr` is replaced by the geometric `hirrK` (preimages of prime divisors of `ℙᵐ_K` irreducible);
  irreducibility over `k` does not imply it (a divisor over `k` may split into conjugate divisors
  over `K`); it holds for general `σ` by `Bertini.irreducible_fibre_over_divisor` applied to `X_K`;
* `Z` is an `NPVar` (so `Z_K` is integral and normal), the base locus is finite.
The proof applies `lefschetzGood_of_goodFibre_nohk` over `K` to `X_K, X'_K, q_K, T_K → U_K, u_K,
Z_K`; the base change facts are the proved lemmas above. -/
theorem lefschetzGood_of_goodFibre_ext [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hdim3 : 3 ≤ topologicalKrullDim X) (hG : IsGraphClosure σ f X' p q)
    (hfin : (baseLocus σ).Finite)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (u : RatPt (j ≫ Pn.toSpec k m))
    (hu : KLOS.Descent.SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K)
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hZ : NPVar Z k (ι ≫ f)) (hdim : topologicalKrullDim X = topologicalKrullDim Z + 1)
    (hcont : ∃ g : fibre π u.1 ⟶ Z, g ≫ ι = fibreι π u.1 ≫ ιT ≫ p)
    (hL : Scheme.Modules.IsAmple X L) (H : Div X) (hH : HasDivClass L H) (hHfin : H.IsFin)
    (hξH : ι (genericPoint Z) ∉ H.supp) (hZ1 : 1 ≤ topologicalKrullDim Z)
    (hBreg : ∀ x ∈ baseLocus σ, IsRegularLocalRing (X.presheaf.stalk x))
    (hRegZ : ∀ w : CodimOne Z, IsRegPt (ι w.1))
    (hirrK : ∀ y : projectiveSpaceOver m (Spec (.of K)), coheight y = 1 →
      IsIrreducible (qBC K q hG.over_k ⁻¹' closure {y})) :
    GeomGood f K ι := by
  haveI : CharZero k := inferInstance
  have hXK := npvar_bc K hX
  have hZK := npvar_bc K hZ
  haveI : CharZero K := hXK.charZero
  haveI : IsIntegral (Bertini.baseChange f K) := hXK.isIntegral
  haveI : IsLocallyNoetherian (Bertini.baseChange f K) := hXK.isLocallyNoetherian
  haveI : IsIntegral (Bertini.baseChange (ι ≫ f) K) := hZK.isIntegral
  haveI : IsLocallyNoetherian (Bertini.baseChange (ι ≫ f) K) := hZK.isLocallyNoetherian
  haveI : IrreducibleSpace (Bertini.baseChange (ι ≫ f) K) := hZK.irreducible
  haveI : IsClosedImmersion (Lefschetz.bcMap (f := f) K ι) :=
    isClosedImmersion_bcMapEq K ι (g := f) (h' := ι ≫ f) rfl
  haveI : IsNormal (Bertini.baseChange f K) := isNormal_of_isNormalScheme hXK.normal
  have hGK := isGraphClosure_bc K hX hG (baseFreeOpen_nonempty_of_finite hX hdim3 hfin)
  haveI : IsIntegral (Bertini.baseChange (p ≫ f) K) := hGK.isIntegral
  haveI : LocallyOfFiniteType (Lefschetz.bcStruct f K) :=
    locallyOfFiniteType_of_isProjectiveHom hXK.proj
  haveI := hGK.isProper_p
  haveI : IsLocallyNoetherian (Bertini.baseChange (p ≫ f) K) :=
    LocallyOfFiniteType.isLocallyNoetherian (Lefschetz.bcMap (f := f) K p ≫ Lefschetz.bcStruct f K)
  haveI := hιT
  have hdimK : topologicalKrullDim (Bertini.baseChange f K) =
      topologicalKrullDim (Bertini.baseChange (ι ≫ f) K) + 1 := by
    rw [topologicalKrullDim_bc K hX, topologicalKrullDim_bc K hZ]; exact hdim
  have hdim3K : 3 ≤ topologicalKrullDim (Bertini.baseChange f K) := by
    rw [topologicalKrullDim_bc K hX]; exact hdim3
  have hBK : IsCodimTwo (baseLocus (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))) := by
    refine isCodimTwo_of_finite hXK hdim3K (isClosed_baseLocus _) ?_
    rw [baseLocus_bc]
    exact finite_preimage_bc K hX (isClosed_baseLocus σ) hfin
  have hSK := settingPn_bc K hS
  have hcommK := bc_hcomm K hG.over_k j π ιT hcomm
  haveI : IsIntegral (fibre (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) (uBC K j u).1) :=
    fibre_isIntegral (jBC K j) hSK (uBC K j u)
  haveI : IsLocallyNoetherian
      (fibre (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) (uBC K j u).1) :=
    fibre_isLocallyNoetherian (jBC K j) hSK (uBC K j u)
  haveI := fibre_isClosedImmersion hGK (jBC K j) hSK (bcMapEq K ιT (bc_hh hG.over_k j π ιT hcomm))
    inferInstance hcommK (uBC K j u)
  obtain ⟨HK, hHK, hHKfin, hξHK⟩ := exists_bcDiv K hX L H hH hHfin ι hξH
  have hprojK : IsProper (Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcStruct f K) := by
    have : Lefschetz.bcMap (f := f) K ι ≫ Lefschetz.bcStruct f K = Lefschetz.bcStruct (ι ≫ f) K :=
      bcMapEq_snd K ι rfl
    rw [this]; exact hZK.isProper
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  exact lefschetzGood_of_goodFibre_nohk (L := Lefschetz.bcModule f K L)
    (σ := fun i => bcΓ K f L (σ i)) hXK hGK hBK (pnIso K m) (jBC K j) hSK
    (bcMapEq K ιT (bc_hh hG.over_k j π ιT hcomm)) inferInstance hcommK (uBC K j u)
    (specKerTorsion_bc K u hu) (Lefschetz.bcMap (f := f) K ι) hZK.normal hdimK
    (exists_fibre_lift_bc K hG.over_k j π ιT hcomm u ι hcont) (isAmple_bc K L hL) HK hHK hHKfin
    hξHK (by rw [topologicalKrullDim_bc K hZ]; exact hZ1) hprojK
    (fun x hx => by
      rw [baseLocus_bc] at hx
      exact isRegularLocalRing_stalk_bc K hX x (hBreg _ hx))
    (fun D hD _ w => isCartierAt_of_isRegPt hD (isRegPt_bcMap_codimOne K hX ι hZ hdim hRegZ w))
    hirrK

end MainExt


