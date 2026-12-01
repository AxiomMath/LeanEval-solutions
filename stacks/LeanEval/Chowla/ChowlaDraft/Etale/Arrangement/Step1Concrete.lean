module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerMultiplicative

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Step 1, concrete instantiation on `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`

Geometry: `y = u · x_{n+1}` on `V` with `u` a unit, so `{y ≠ 0} = pr₂⁻¹ 𝔾_m`, giving a pullback
square `U → 𝔾_m`, `V → 𝔸¹`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

namespace ChowlaDraft

section Geometry

variable (K : Type u) [Field K] (n : ℕ)

/-- The last coordinate `x_{n+1}` on `V = D(x₁⋯x_n)`. -/
noncomputable abbrev pr2V : (initOpen K n).toScheme ⟶ affineLine K :=
  (initOpen K n).ι ≫ coordMap K (n + 1) (Fin.last n)

/-- The function `y = x₁⋯x_{n+1}` on `V`. -/
noncomputable abbrev yV : (initOpen K n).toScheme ⟶ affineLine K :=
  (initOpen K n).ι ≫ prodMap K (n + 1)

theorem yV_appTop_coordinate :
    (yV K n).appTop (coordinate K) =
      ((isUnit_tauProd K (initCoords n)).unit : Γ((initOpen K n).toScheme, ⊤)ˣ) *
        (pr2V K n).appTop (coordinate K) := by
  change ((initOpen K n).ι ≫ prodMap K (n + 1)).appTop (coordinate K) = _
  rw [initOpen_ι_prodMap, Scheme.Hom.comp_appTop]
  change (tauHom K _ _ _).appTop ((coordMap K (n + 1) (Fin.last n)).appTop (coordinate K)) = _
  rw [coordMap_appTop_coordinate, tauHom_appTop_coord, if_pos rfl, mul_comm]
  change _ = _ * (initOpen K n).ι.appTop ((coordMap K (n + 1) (Fin.last n)).appTop (coordinate K))
  rw [coordMap_appTop_coordinate]
  rfl

theorem preimage_punctured_eq {S : Scheme.{u}} (f : S ⟶ affineLine K) :
    f ⁻¹ᵁ punctured K = S.basicOpen (f.appTop (coordinate K)) := by
  rw [← Scheme.preimage_basicOpen_top]

theorem yV_preimage_eq : yV K n ⁻¹ᵁ punctured K = pr2V K n ⁻¹ᵁ punctured K := by
  rw [preimage_punctured_eq, preimage_punctured_eq, yV_appTop_coordinate, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ (Units.isUnit _), top_inf_eq]

/-- `U = {y ≠ 0} ⊂ V`. -/
noncomputable abbrev UV : (initOpen K n).toScheme.Opens := yV K n ⁻¹ᵁ punctured K

/-- The restriction of `x_{n+1}` to `U`, as a map to `𝔾_m`. -/
noncomputable def pr2U : (UV K n).toScheme ⟶ (punctured K).toScheme :=
  IsOpenImmersion.lift (punctured K).ι ((UV K n).ι ≫ pr2V K n) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : (UV K n).ι.base x ∈ pr2V K n ⁻¹ᵁ punctured K := by
      rw [← yV_preimage_eq]; exact x.2
    exact hx)

@[reassoc (attr := simp)]
theorem pr2U_ι : pr2U K n ≫ (punctured K).ι = (UV K n).ι ≫ pr2V K n :=
  IsOpenImmersion.lift_fac _ _ _

/-- `{y ≠ 0} = pr₂⁻¹ 𝔾_m`: the restriction square. -/
theorem isPullback_pr2U : IsPullback (pr2U K n) (UV K n).ι (punctured K).ι (pr2V K n) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (pr2U_ι K n).symm ?_
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
  exact (yV_preimage_eq K n).symm

/-- A map to `𝔾_m` from a unit section. -/
noncomputable def toPunctured {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) (s : Γ(S, ⊤))
    (hs : IsUnit s) : S ⟶ (punctured K).toScheme :=
  IsOpenImmersion.lift (punctured K).ι
    (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      have h : (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) ⁻¹ᵁ punctured K = ⊤ := by
        rw [preimage_punctured_eq]
        have : (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)).appTop (coordinate K)
            = s := AffineSpace.homOfVector_appTop_coord _ _ _
        rw [this]
        exact Scheme.basicOpen_of_isUnit _ hs
      have : x ∈ (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) ⁻¹ᵁ punctured K := by
        rw [h]; trivial
      exact this)

theorem tSec_toPunctured {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) (s : Γ(S, ⊤)) (hs : IsUnit s) :
    ChowlaDraft.KummerSquare.tSec (toPunctured K f s hs) = s := by
  unfold ChowlaDraft.KummerSquare.tSec toPunctured
  rw [IsOpenImmersion.lift_fac]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- `u = x₁⋯x_n : V ⟶ 𝔾_m`. -/
noncomputable def uV : (initOpen K n).toScheme ⟶ (punctured K).toScheme :=
  toPunctured K ((initOpen K n).ι ≫ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) ↘ Spec (.of K))
    _ (isUnit_tauProd K (initCoords n))

/-- `y|_U : U ⟶ 𝔾_m`. -/
noncomputable abbrev yU : (UV K n).toScheme ⟶ (punctured K).toScheme := yV K n ∣_ punctured K

theorem tSec_yU_eq : ChowlaDraft.KummerSquare.tSec (yU K n) =
    ChowlaDraft.KummerSquare.tSec ((UV K n).ι ≫ uV K n) *
      ChowlaDraft.KummerSquare.tSec (pr2U K n) := by
  have h1 : ChowlaDraft.KummerSquare.tSec (yU K n) = (UV K n).ι.appTop ((yV K n).appTop (coordinate K)) := by
    unfold ChowlaDraft.KummerSquare.tSec
    change (yU K n ≫ (punctured K).ι).appTop _ = _
    rw [morphismRestrict_ι]
    rfl
  have h2 : ChowlaDraft.KummerSquare.tSec (pr2U K n) =
      (UV K n).ι.appTop ((pr2V K n).appTop (coordinate K)) := by
    unfold ChowlaDraft.KummerSquare.tSec
    rw [pr2U_ι]
    rfl
  have h3 : ChowlaDraft.KummerSquare.tSec ((UV K n).ι ≫ uV K n) =
      (UV K n).ι.appTop ((isUnit_tauProd K (initCoords n)).unit : Γ((initOpen K n).toScheme, ⊤)) := by
    have : ChowlaDraft.KummerSquare.tSec ((UV K n).ι ≫ uV K n) =
        (UV K n).ι.appTop (ChowlaDraft.KummerSquare.tSec (uV K n)) := rfl
    rw [this, uV, tSec_toPunctured]
    rfl
  rw [h1, h2, h3, yV_appTop_coordinate, map_mul]

end Geometry

end ChowlaDraft

namespace ChowlaDraft
section Inst
variable (K : Type u) [Field K] (n : ℕ)

instance : IsAffine (initOpen K n).toScheme := inferInstance

instance isLocallyNoetherian_affineSpace (m : ℕ) :
    IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); Spec (.of K)) :=
  LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); Spec (.of K)) ↘ Spec (.of K))

instance : IsAffine (UV K n).toScheme := by
  have h : UV K n = (initOpen K n).toScheme.basicOpen
      ((yV K n).appTop (coordinate K)) := preimage_punctured_eq K (yV K n)
  rw [h]
  exact (isAffineOpen_top _).basicOpen _

instance : IsNoetherian (UV K n).toScheme where

theorem nonempty_UV : Nonempty (UV K n).toScheme := by
  let p : Spec (.of K) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) :=
    AffineSpace.homOfVector (𝟙 _) (fun _ => (1 : Γ(Spec (.of K), ⊤)))
  have hc : ∀ i, p.appTop (AffineSpace.coord (Spec (.of K)) i) = 1 := fun i =>
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hprod : ∀ R : Finset (ULift.{u} (Fin (n + 1))), p.appTop (prodCoord K R) = 1 := fun R => by
    simp [prodCoord, hc]
  let x := p.base (Classical.arbitrary (Spec (.of K)))
  have hx1 : x ∈ initOpen K n := by
    have : p ⁻¹ᵁ initOpen K n = ⊤ := by
      show p ⁻¹ᵁ (𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K))).basicOpen _ = ⊤
      rw [Scheme.preimage_basicOpen_top, hprod]
      exact Scheme.basicOpen_of_isUnit _ isUnit_one
    have h : Classical.arbitrary (Spec (.of K)) ∈ p ⁻¹ᵁ initOpen K n := by rw [this]; trivial
    exact h
  have hx2 : x ∈ prodMap K (n + 1) ⁻¹ᵁ punctured K := by
    have : p ⁻¹ᵁ (prodMap K (n + 1) ⁻¹ᵁ punctured K) = ⊤ := by
      rw [← Scheme.Hom.comp_preimage, preimage_punctured_eq, Scheme.Hom.comp_appTop]
      change Scheme.basicOpen _ (p.appTop ((prodMap K (n + 1)).appTop (coordinate K))) = ⊤
      rw [prodMap_appTop_coordinate, map_prod]
      simp only [hc, Finset.prod_const_one]
      exact Scheme.basicOpen_of_isUnit _ isUnit_one
    have h : Classical.arbitrary (Spec (.of K)) ∈ p ⁻¹ᵁ (prodMap K (n + 1) ⁻¹ᵁ punctured K) := by
      rw [this]; trivial
    exact h
  exact ⟨⟨⟨x, hx1⟩, hx2⟩⟩

instance : IsIntegral (UV K n).toScheme := by
  haveI := nonempty_UV K n
  haveI : IsOpenImmersion ((UV K n).ι ≫ (initOpen K n).ι) := inferInstance
  exact isIntegral_of_isOpenImmersion ((UV K n).ι ≫ (initOpen K n).ι)

instance : ConnectedSpace (UV K n).toScheme := by
  haveI : IrreducibleSpace (UV K n).toScheme := inferInstance
  exact IrreducibleSpace.connectedSpace _
end Inst
end ChowlaDraft

namespace ChowlaDraft
section Forget
open Stacks.EtaleCohomology

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules in
/-- Forgetting the module structure commutes with inverse image. -/
noncomputable def forgetInverseImageIso {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ]
    (M : EtaleModules.{u, 0} Λ X) :
    (etaleModuleForgetAb.{u, 0} Λ Y).obj ((etaleModuleInverseImage.{u, 0} Λ f).obj M) ≅
      (smallEtalePullbackAb f).obj ((etaleModuleForgetAb.{u, 0} Λ X).obj M) :=
  (asIso ((etaleModuleInverseImageForget.{u, 0} Λ f).natTrans.app M)).symm ≪≫
    ((smallEtalePullbackAbIsoEtaleAbelianInverseImage f).app _).symm

end Forget

section Main
open Stacks.EtaleCohomology MonoidalCategory ChowlaDraft.KummerSquare

/-- A closed immersion complementary to an open immersion. -/
theorem exists_closedComplement {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧
      Set.range j.base = (Set.range i.base)ᶜ := by
  let Zc : TopologicalSpace.Closeds X :=
    ⟨(Set.range j.base)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  refine ⟨_, (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι, inferInstance, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  exact (compl_compl _).symm

attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits in
/-- **Step 1 on `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`** (concrete instantiation of
`nonempty_directImage_single_iso_tensor`).  With `g : {y ≠ 0} ↪ V`, `y = x₁⋯x_{n+1}`,
`u = x₁⋯x_n : V → 𝔾_m`, `M₀` the Kummer module: `Rg_*(y^* M₀) ≅ u^* M₀ ⊗ pr₂^*(j₁_! M₀)`
in `D⁺(V)` (both sides placed in degree 0). -/
theorem nonempty_directImage_yPullback_iso_tensor (K : Type u) [Field K] [IsSepClosed K] (n : ℕ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K))
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    Nonempty ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) (UV K n).ι).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (yU K n)).obj (kummerModule K ℓ))) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ) (initOpen K n).toScheme).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (𝟙 (initOpen K n).toScheme)).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (uV K n)).obj (kummerModule K ℓ)))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pr2V K n)).obj
            ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (punctured K).ι).obj
              (kummerModule K ℓ))))) := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  obtain ⟨Z, i, hi, hij⟩ := exists_closedComplement (UV K n).ι
  haveI := hi
  obtain ⟨eL⟩ := nonempty_iso_forget_cokernel_unit_of_isQuadraticKummerSheaf hℓ2 h2K hL₀
  obtain ⟨m⟩ := nonempty_inverseImage_kummerModule_mul_iso (K := K) ℓ h2K (UV K n).toScheme
    (((UV K n).ι ≫ 𝟙 _) ≫ uV K n) (pr2U K n) (yU K n) (by
      rw [tSec_yU_eq]
      simp only [Category.comp_id])
  have e : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (yU K n)).obj (kummerModule K ℓ) ≅
      ((etaleModuleTensor.{u, 0} (ZMod ℓ) (UV K n).toScheme).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) ((UV K n).ι ≫ 𝟙 (initOpen K n).toScheme)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (uV K n)).obj (kummerModule K ℓ)))).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pr2U K n)).obj (kummerModule K ℓ)) :=
    m ≪≫ tensorIso
      ((etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ) ((UV K n).ι ≫ 𝟙 _) (uV K n)).app _)
      (Iso.refl _)
  refine nonempty_directImage_single_iso_tensor (UV K n).ι (punctured K).ι (pr2V K n) (pr2U K n)
    (isPullback_pr2U K n) (𝟙 _) i hij (ZMod ℓ) _ _ _ e ?_
  refine isZero_inverseImage_derivedDirectImage_single_of_stalks _ i (ZMod ℓ) _ ?_
  intro q Ω _ _ w
  have hz : Set.range ((w ≫ i) ≫ yV K n).base ⊆ ((punctured K : Set (affineLine K)))ᶜ := by
    rintro _ ⟨t, rfl⟩ hmem
    have h1 : (w ≫ i).base t ∈ UV K n := hmem
    have h2 : (w ≫ i).base t ∈ Set.range (UV K n).ι.base := by
      rw [Scheme.Opens.range_ι]; exact h1
    rw [hij] at h2
    exact h2 ⟨w.base t, rfl⟩
  have key := isZero_stalk_rightDerived_initOpen K n hℓ0 hℓ hodd hL₀ q (w ≫ i) hz
  refine key.of_iso ?_
  refine ((smallEtaleStalkAb (w ≫ i)).mapIso (((smallEtalePushforwardAb (UV K n).ι).rightDerived
    q).mapIso ?_)).symm
  exact (forgetInverseImageIso (yU K n) (ZMod ℓ) (kummerModule K ℓ) ≪≫
    (smallEtalePullbackAb (yU K n)).mapIso eL.symm).symm

end Main
end ChowlaDraft
