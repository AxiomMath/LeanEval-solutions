module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.InitOpenKunnethGeometry
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Step1Concrete
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KunnethVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.SmallModelForget

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Künneth step on `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`

`Rg_*(y^*L₀) ≅ pr₁^*A ⊗ pr₂^*(j₁_! L₀)` on `V ≅ 𝔸¹ × W'` (Step 1, `Step1Concrete`) and the Künneth
vanishing `exists_isZero_stalk_rightDerived_pushforward_sheafTensor_of_open` give the vanishing
of `R^q (V.ι)_* (g_* y^*L₀)` at the origin, from the stalk vanishing for `n` coordinates.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity Stacks.EtaleCohomology.EtaleCoefficients

namespace ChowlaDraft

section

variable (K : Type u) [Field K] (ℓ : ℕ) (n : ℕ)

/-- The abelian sheaf `fst^*(pr₁^*N) ⊗ snd^*A'` on `(𝔸¹ ×_K 𝔸^n) ×_{𝔸^n} W'`, the shape appearing
in `exists_isZero_stalk_rightDerived_pushforward_sheafTensor_of_open`. -/
noncomputable abbrev kunnethSheaf
    (N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (affineLine K)))
    (A' : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (kunnethW K n).toScheme)) :
    Sheaf (pullback (ksnd K n) (kunnethW K n).ι).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj
    (((Stacks.SheafOfModules.Tensor.sheafTensor
      (ringedTopos (ULift.{u + 1} (ZMod ℓ)) (pullback (ksnd K n) (kunnethW K n).ι)).O).obj
      ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
        (pullback.fst (ksnd K n) (kunnethW K n).ι)).pullbackTopos.obj
        ((ringedToposHom (ULift.{u + 1} (ZMod ℓ)) (kfst K n)).pullbackTopos.obj N))).obj
      ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
        (pullback.snd (ksnd K n) (kunnethW K n).ι)).pullbackTopos.obj A'))

theorem initProj_coordMap (i : Fin n) :
    initProj K n ≫ coordMap K n i = coordMap K (n + 1) i.castSucc := by
  refine AffineSpace.hom_ext ?_ fun j => ?_
  · rw [Category.assoc, coordMap_over', initProj, AffineSpace.reindex_over, coordMap_over']
  · obtain ⟨j⟩ := j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordMap_appTop_coord_zero,
      coordMap_appTop_coord_zero, initProj, AffineSpace.reindex_appTop_coord]

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits in
/-- **Step 1 at the level of abelian sheaves** (`H⁰` of `nonempty_directImage_yPullback_iso_tensor`):
`g_* y^*L₀ ≅ forget (u^*M₀ ⊗ pr₂^*(j₁_! M₀))` on `V`. -/
theorem nonempty_pushforward_yPullback_iso_forget_tensor [IsSepClosed K] [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K))
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    Nonempty ((smallEtalePushforwardAb (UV K n).ι).obj
        ((smallEtalePullbackAb (yU K n)).obj L₀) ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) (initOpen K n).toScheme).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ) (initOpen K n).toScheme).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (𝟙 (initOpen K n).toScheme)).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (uV K n)).obj (kummerModule K ℓ)))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pr2V K n)).obj
            ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (punctured K).ι).obj
              (kummerModule K ℓ))))) := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  obtain ⟨eL⟩ := nonempty_iso_forget_cokernel_unit_of_isQuadraticKummerSheaf hℓ2 h2K hL₀
  obtain ⟨e⟩ := nonempty_directImage_yPullback_iso_tensor K n hℓ hodd h2K hL₀
  set M := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (yU K n)).obj (kummerModule K ℓ) with hM
  refine ⟨(smallEtalePushforwardAb (UV K n).ι).mapIso
      ((smallEtalePullbackAb (yU K n)).mapIso eL ≪≫ (forgetInverseImageIso (yU K n) (ZMod ℓ)
        (kummerModule K ℓ)).symm) ≪≫
    (etaleModuleDirectImageForgetAbIso (ZMod ℓ) (UV K n).ι).symm.app M ≪≫
    (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).mapIso
      (((rightDerivedFunctorPlusZeroIso (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (UV K n).ι)).app M)
        ≪≫ (DerivedCategory.Plus.homologyFunctor _ 0).mapIso e ≪≫
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso _).app _)⟩

theorem prod_initCoords {M : Type*} [CommMonoid M] (f : ULift.{u} (Fin (n + 1)) → M) :
    ∏ x ∈ initCoords.{u} n, f x = ∏ j : Fin n, f (ULift.up j.castSucc) := by
  rw [initCoords_eq_image,
    Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective _ (ULift.up.inj h))]

theorem kunnethV_snd_restrict :
    (kunnethV K n).hom ≫ pullback.snd (ksnd K n) (kunnethW K n).ι ≫ (prodMap K n ∣_ punctured K) =
      uV K n := by
  rw [← cancel_mono (punctured K).ι]
  have h1 : uV K n ≫ (punctured K).ι = (initOpen K n).ι ≫ initProj K n ≫ prodMap K n := by
    unfold uV toPunctured
    rw [IsOpenImmersion.lift_fac]
    refine AffineSpace.hom_ext ?_ fun i => ?_
    · simp only [Category.assoc, AffineSpace.homOfVector_over]
      rw [prodMap, AffineSpace.homOfVector_over, initProj, AffineSpace.reindex_over]
    · obtain ⟨i⟩ := i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      rw [AffineSpace.homOfVector_appTop_coord]
      change _ = (_ ≫ initProj K n ≫ prodMap K n).appTop (coordinate K)
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [prodMap_appTop_coordinate, prodCoord, map_prod, map_prod, map_prod]
      simp only [initProj, AffineSpace.reindex_appTop_coord]
      rw [prod_initCoords]
  have h2 : (kunnethV K n).hom ≫ pullback.snd (ksnd K n) (kunnethW K n).ι ≫
      (prodMap K n ∣_ punctured K) ≫ (punctured K).ι =
      (initOpen K n).ι ≫ initProj K n ≫ prodMap K n := by
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← pullback.condition_assoc, kunnethV_hom_fst_assoc, kunnethHom_snd_assoc]
  simpa only [Category.assoc] using h2.trans h1.symm

theorem kunnethV_fst_kfst :
    (kunnethV K n).hom ≫ pullback.fst (ksnd K n) (kunnethW K n).ι ≫ kfst K n = pr2V K n := by
  rw [kunnethV_hom_fst_assoc, kunnethHom_fst]

/-- Every étale `ZMod ℓ`-module has a module-sheaf lift (an object of
`SheafOfModules (etaleRing (ULift (ZMod ℓ)))`) with the same underlying abelian sheaf. -/
theorem exists_etaleToSheaf_iso_forget (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    (M : EtaleModules.{u, 0} (ZMod ℓ) X) :
    ∃ M' : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) X),
      Nonempty ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X).obj M' ≅
        (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).obj M) := by
  obtain ⟨M', ⟨e⟩⟩ := (mem_essImage_etaleToSheaf_iff ℓ X _).2
    (nsmul_id_forgetZMod_eq_zero ℓ X M)
  exact ⟨M', ⟨e⟩⟩

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules in
/-- `etaleModulesEquivalence` carries `⊗` of étale modules to `sheafTensor` over the constant
ringed site (objectwise; from `PR2.nonempty_etaleModulesEquivalence_tensorRightIso`). -/
theorem nonempty_etaleModulesEquivalence_obj_tensor_iso (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    (M₁ M₂ : EtaleModules.{u, 0} (ZMod ℓ) X) :
    Nonempty ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ) X).obj M₁).obj M₂) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor
        (etaleRingedSite.{u, 0} (ZMod ℓ) X).O).obj
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj M₁)).obj
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj M₂)) := by
  obtain ⟨e⟩ := PR2.nonempty_etaleModulesEquivalence_tensorRightIso (ℓ := ℓ) M₂
  exact ⟨e.app M₁⟩

/-- Pullback of sheaves of modules along the comparison of the two
small models `smallModelHom` (an equivalence) commutes with `sheafTensor`. -/
theorem nonempty_smallModelHom_pullbackTopos_tensor_iso (ℓ : ℕ) (X : Scheme.{u})
    (B₁ B₂ : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (smallModelTopos (ZMod ℓ) X).O)) :
    Nonempty ((smallModelHom (ZMod ℓ) X).pullbackTopos.obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor (smallModelTopos (ZMod ℓ) X).O).obj B₁).obj
          B₂) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor
        (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj
        ((smallModelHom (ZMod ℓ) X).pullbackTopos.obj B₁)).obj
        ((smallModelHom (ZMod ℓ) X).pullbackTopos.obj B₂)) :=
  ⟨Stacks.Sheaves.DerivedPullback.pullbackToposTensorIsoApp _
    (isMorphismOfSites_smallModelHom (ZMod ℓ) X) B₁ B₂⟩

/-- The underlying abelian sheaf (on the small étale site) of the
module sheaf `ι^* Φ M` is the underlying abelian sheaf of `M`: `Φ = etaleModulesEquivalence`
(small model `AsSmall`), `ι = smallModelHom` (to the small model `Site X`). -/
theorem nonempty_etaleToSheaf_smallModelHom_pullback_iso_forget (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Scheme.{u}) (M : EtaleModules.{u, 0} (ZMod ℓ) X) :
    Nonempty ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X).obj
      ((smallModelHom (ZMod ℓ) X).pullbackTopos.obj
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj M)) ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).obj M) := by
  exact ⟨etaleToSheafSmallModelHomPullbackIso (ZMod ℓ) X M⟩

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules in
/-- The tensor product of étale `ZMod ℓ`-modules agrees, after forgetting to abelian sheaves,
with `sheafTensor` of module-sheaf lifts. -/
theorem nonempty_forget_tensor_iso_etaleToSheaf_sheafTensor (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Scheme.{u}) (M₁ M₂ : EtaleModules.{u, 0} (ZMod ℓ) X)
    (N₁ N₂ : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) X))
    (e₁ : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj N₁ ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj M₁)
    (e₂ : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj N₂ ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj M₂) :
    Nonempty ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj
      (((etaleModuleTensor.{u, 0} (ZMod ℓ) X).obj M₁).obj M₂) ≅
      (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj N₁).obj N₂)) := by
  obtain ⟨a⟩ := nonempty_etaleModulesEquivalence_obj_tensor_iso ℓ X M₁ M₂
  obtain ⟨b⟩ := nonempty_smallModelHom_pullbackTopos_tensor_iso ℓ X
    ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj M₁)
    ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) X).functor.obj M₂)
  obtain ⟨c₀⟩ := nonempty_etaleToSheaf_smallModelHom_pullback_iso_forget ℓ X (((etaleModuleTensor.{u, 0} (ZMod ℓ) X).obj M₁).obj M₂)
  obtain ⟨c₁⟩ := nonempty_etaleToSheaf_smallModelHom_pullback_iso_forget ℓ X M₁
  obtain ⟨c₂⟩ := nonempty_etaleToSheaf_smallModelHom_pullback_iso_forget ℓ X M₂
  have f₁ := (etaleToSheafZModFullyFaithful ℓ X).preimageIso (e₁ ≪≫ c₁.symm)
  have f₂ := (etaleToSheafZModFullyFaithful ℓ X).preimageIso (e₂ ≪≫ c₂.symm)
  exact ⟨c₀.symm ≪≫ (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X).mapIso
    (((smallModelHom (ZMod ℓ) X).pullbackTopos.mapIso a) ≪≫ b ≪≫
      (((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).mapIso f₁.symm).app _) ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj _).mapIso f₂.symm)⟩

/-- The inverse image of a module-sheaf lift is a module-sheaf lift of the inverse image. -/
theorem nonempty_etaleToSheaf_pullbackTopos_iso_forget_inverseImage (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : EtaleModules.{u, 0} (ZMod ℓ) Y)
    (N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) Y))
    (e : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj N ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj M) :
    Nonempty ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj
      ((ringedToposHom (ULift.{u + 1} (ZMod ℓ)) f).pullbackTopos.obj N) ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj M)) :=
  ⟨(EtaleCoefficients.pullbackEtaleToSheafIso ℓ f).app N ≪≫
    (smallEtalePullbackAb f).mapIso e ≪≫ (forgetInverseImageIso f (ZMod ℓ) M).symm⟩

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules in
/-- **Compatibility of the EtaleModules monoidal structure and inverse image with `sheafTensor`
and `pullbackTopos`** (assembled from `nonempty_forget_tensor_iso_etaleToSheaf_sheafTensor`,
`nonempty_etaleToSheaf_pullbackTopos_iso_forget_inverseImage` and the braiding): for lifts `N`,
`A'` of `forget J`, `forget Mw`,
`forget (snd^* Mw ⊗ fst^* kfst^* J) ≅ kunnethSheaf N A'`. -/
theorem nonempty_forget_tensor_iso_kunnethSheaf (ℓ : ℕ) [Fact ℓ.Prime]
    (J : EtaleModules.{u, 0} (ZMod ℓ) (affineLine K))
    (Mw : EtaleModules.{u, 0} (ZMod ℓ) (kunnethW K n).toScheme)
    (N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (affineLine K)))
    (A' : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (kunnethW K n).toScheme))
    (eN : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj N ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj J)
    (eA : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj A' ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj Mw) :
    Nonempty ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj
      (((etaleModuleTensor.{u, 0} (ZMod ℓ) (pullback (ksnd K n) (kunnethW K n).ι)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (pullback.snd (ksnd K n) (kunnethW K n).ι)).obj Mw)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (pullback.fst (ksnd K n) (kunnethW K n).ι)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (kfst K n)).obj J))) ≅
      kunnethSheaf K ℓ n N A') := by
  obtain ⟨p₁⟩ := nonempty_etaleToSheaf_pullbackTopos_iso_forget_inverseImage ℓ (kfst K n) J N eN
  obtain ⟨p₂⟩ := nonempty_etaleToSheaf_pullbackTopos_iso_forget_inverseImage ℓ
    (pullback.fst (ksnd K n) (kunnethW K n).ι) _ _ p₁
  obtain ⟨p₃⟩ := nonempty_etaleToSheaf_pullbackTopos_iso_forget_inverseImage ℓ
    (pullback.snd (ksnd K n) (kunnethW K n).ι) Mw A' eA
  obtain ⟨t⟩ := nonempty_forget_tensor_iso_etaleToSheaf_sheafTensor ℓ _ _ _ _ _ p₂ p₃
  letI := etaleModuleMonoidalCategory.{u, 0} (ZMod ℓ) (pullback (ksnd K n) (kunnethW K n).ι)
  letI := etaleModuleBraidedCategory.{u, 0} (ZMod ℓ) (pullback (ksnd K n) (kunnethW K n).ι)
  exact ⟨(etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).mapIso (β_ _ _) ≪≫ t⟩

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules HasDerivedCategory.standard in
/-- Step 1 in sheaf form: with `A'` a module-sheaf lift of
`A = (∏ x_k)^* L₀` on `W' ⊂ 𝔸^n` there is a module sheaf `N` on `𝔸¹` (namely `j₁_! L₀`) such that
`g_* y^* L₀ ≅ β^*(fst^*pr₁^*N ⊗ snd^*A')` as abelian sheaves on `V`, `g : {y ≠ 0} ↪ V`.  Follows from
`nonempty_directImage_yPullback_iso_tensor` (derived, `EtaleModules` over `ZMod ℓ`) by taking
`H⁰`, forgetting to `Ab`, and the plumbing `EtaleModules (ZMod ℓ) ≃ SheafOfModules (ULift (ZMod ℓ))`
(`PR2TensorCompat`, `PR2RestrictScalarsMonoidal`). -/
theorem exists_nonempty_iso_pushforward_kunnethSheaf [IsSepClosed K] [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K))
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀)
    (A' : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (kunnethW K n).toScheme))
    (e : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj A' ≅
      (smallEtalePullbackAb (prodMap K n ∣_ punctured K)).obj L₀) :
    ∃ N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) (affineLine K)),
      Nonempty ((smallEtalePushforwardAb
          ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι)).obj
          ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj
            L₀) ≅
        (smallEtalePullbackAb (kunnethV K n).hom).obj (kunnethSheaf K ℓ n N A')) := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  obtain ⟨eL⟩ := nonempty_iso_forget_cokernel_unit_of_isQuadraticKummerSheaf hℓ2 h2K hL₀
  obtain ⟨S1⟩ := nonempty_pushforward_yPullback_iso_forget_tensor K ℓ n hℓ hodd h2K hL₀
  set M0 := kummerModule K ℓ with hM0
  set J := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (punctured K).ι).obj M0 with hJ
  set q := prodMap K n ∣_ punctured K with hq
  set Mw := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) q).obj M0 with hMw
  obtain ⟨N, ⟨eN⟩⟩ := exists_etaleToSheaf_iso_forget ℓ _ J
  -- `A'` is a lift of `Mw`
  have eA : (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj A' ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).obj Mw :=
    e ≪≫ (smallEtalePullbackAb q).mapIso eL ≪≫ (forgetInverseImageIso q (ZMod ℓ) M0).symm
  obtain ⟨B1⟩ := nonempty_forget_tensor_iso_kunnethSheaf K n ℓ J Mw N A' eN eA
  set β := (kunnethV K n).hom with hβ
  set Tpp := ((etaleModuleTensor.{u, 0} (ZMod ℓ) (pullback (ksnd K n) (kunnethW K n).ι)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (pullback.snd (ksnd K n) (kunnethW K n).ι)).obj Mw)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (pullback.fst (ksnd K n) (kunnethW K n).ι)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (kfst K n)).obj J)) with hTpp
  have i1 : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (𝟙 (initOpen K n).toScheme)).obj
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (uV K n)).obj M0) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd (ksnd K n) (kunnethW K n).ι)).obj
          Mw) :=
    (etaleModuleInverseImageIdIso.{u, 0} (ZMod ℓ) _).app _ ≪≫
    (etaleModuleInverseImageCompIso'.{u, 0} (ZMod ℓ) β (pullback.snd _ _ ≫ q) (uV K n)
      (kunnethV_snd_restrict K n).symm).app M0 ≪≫
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).mapIso
      ((etaleModuleInverseImageCompIso'.{u, 0} (ZMod ℓ) (pullback.snd (ksnd K n) (kunnethW K n).ι) q _ rfl).app M0)
  have i2 : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pr2V K n)).obj J ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst (ksnd K n) (kunnethW K n).ι)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (kfst K n)).obj J)) :=
    (etaleModuleInverseImageCompIso'.{u, 0} (ZMod ℓ) β (pullback.fst _ _ ≫ kfst K n) (pr2V K n)
      (kunnethV_fst_kfst K n).symm).app J ≪≫
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).mapIso
      ((etaleModuleInverseImageCompIso'.{u, 0} (ZMod ℓ) (pullback.fst (ksnd K n) (kunnethW K n).ι) (kfst K n) _ rfl).app J)
  have iT : (((etaleModuleTensor.{u, 0} (ZMod ℓ) (initOpen K n).toScheme).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (𝟙 (initOpen K n).toScheme)).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (uV K n)).obj M0))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pr2V K n)).obj J)) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj Tpp :=
    MonoidalCategory.tensorIso i1 i2 ≪≫
      (etaleModuleInverseImageTensorIso.{u, 0} (ZMod ℓ) β _ _).symm
  exact ⟨N, ⟨S1 ≪≫ (etaleModuleForgetAb.{u, 0} (ZMod ℓ) _).mapIso iT ≪≫
    forgetInverseImageIso β (ZMod ℓ) Tpp ≪≫ (smallEtalePullbackAb β).mapIso B1⟩⟩

end

attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory in
/-- **Künneth step at the origin.**  For `n ≥ 1`, `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`, `g : {y ≠ 0} ↪ V`,
`y = x₁⋯x_{n+1}`: the stalks of `R^q (V.ι)_* (g_* y^*L₀)` at a geometric point of `𝔸^{n+1}` with all
coordinates zero vanish, given the same for `R^p j'_* ((∏ x_k)^* L₀)` on `𝔸^n` (`horigin`).
Proof: `𝔸^{n+1} ≅ 𝔸¹ × 𝔸^n` (`kunnethHom`), `V ≅ (𝔸¹ × 𝔸^n) ×_{𝔸^n} W'` (`kunnethV`),
`g_* y^*L₀ ≅ pr₁^* A ⊗ pr₂^* (j₁_! L₀)` (Step 1) and Künneth vanishing. -/
theorem isZero_stalk_rightDerived_initOpen_pushforward_origin (K : Type u) [Field K]
    [IsSepClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ)
    (h2K : IsUnit (2 : K)) (n : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀)
    (horigin : ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K))),
      (∀ i, Set.range (z ≫ coordMap K n i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) →
      IsZero ((smallEtaleStalkAb z).obj
        (((smallEtalePushforwardAb (prodMap K n ⁻¹ᵁ punctured K).ι).rightDerived q).obj
          ((smallEtalePullbackAb (prodMap K n ∣_ punctured K)).obj L₀))))
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)))
    (hz : ∀ i, Set.range (z ≫ coordMap K (n + 1) i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (initOpen K n).ι).rightDerived q).obj
        ((smallEtalePushforwardAb
          ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι)).obj
          ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj
            L₀)))) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hA0 : ℓ • 𝟙 ((smallEtalePullbackAb (prodMap K n ∣_ punctured K)).obj L₀) = 0 := by
    have h := nsmul_id_of_isQuadraticKummerSheaf hL₀
    have h' := (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff _ _).2
      (zsmul_eq_zero_of_additive (smallEtalePullbackAb (prodMap K n ∣_ punctured K)) L₀ (ℓ : ℤ)
        ((Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff _ _).1 (by
          rw [natCast_zsmul]; exact h)))
    rwa [natCast_zsmul] at h'
  set z' := z ≫ kunnethHom K n with hz'
  have hzs : z' ≫ ksnd K n = z ≫ initProj K n := by rw [hz', Category.assoc, kunnethHom_snd]
  have hA : ∀ p : ℕ, IsZero ((smallEtaleStalkAb (z' ≫ ksnd K n)).obj
      (((smallEtalePushforwardAb (kunnethW K n).ι).rightDerived p).obj
        ((smallEtalePullbackAb (prodMap K n ∣_ punctured K)).obj L₀))) := fun p => by
    rw [hzs]
    refine horigin p (z ≫ initProj K n) fun i => ?_
    rw [Category.assoc, initProj_coordMap]
    exact hz _
  obtain ⟨A', ⟨eA⟩, hK⟩ := exists_isZero_stalk_rightDerived_pushforward_sheafTensor_of_open K ℓ hℓ
    (affineLine K ↘ Spec (.of K)) (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K))
    (kunnethW K n).ι _ hA0 z' hA
  obtain ⟨N, ⟨eF⟩⟩ := exists_nonempty_iso_pushforward_kunnethSheaf K ℓ n hℓ hodd h2K hL₀ A' eA
  have h := hK N q
  obtain ⟨t⟩ := nonempty_stalk_rightDerived_iso_of_isos (initOpen K n).ι
    (pullback.fst (ksnd K n) (kunnethW K n).ι) (kunnethV K n) (asIso (kunnethHom K n))
    (by simp) (kunnethSheaf K ℓ n N A') _ eF q z
  exact h.of_iso t

end ChowlaDraft
