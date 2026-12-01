module

public import LeanEval.Chowla.ChowlaDraft.Etale.OldEnd
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ExtensionByZeroEqPushforward
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafMul

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Multiplicativity of the quadratic Kummer sheaf on `𝔾_m`

Part 1: comparison of the covers `y² = α^* g` (`g` a unit of a ring `R`, `α : P ⟶ Spec R`) and
`s² = β^* t` (`β : P ⟶ 𝔾_m`) when `α^* g = β^* t · c²` — an `A`-free version of
`ChowlaDraft.KummerSquare.nonempty_inverseImage_cokernel_unit_iso_quadratic`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ChowlaDraft.KummerSquare

variable {K : Type u} [Field K]

open ChowlaDraft.Pencil ChowlaDraft.QuadraticCover

section CoverR

variable {R : Type u} [CommRing R] (g : Rˣ) {P : Scheme.{u}} (α : P ⟶ Spec (.of R))
  (β : P ⟶ (punctured K).toScheme)

/-- The fibre product `P ×_{Spec R} {y² = g}`. -/
noncomputable abbrev YYR := pullback (coverHom (g : R)) α

section IsoR

variable (c : Γ(P, ⊤)ˣ) (h : specHom α (g : R) = tSec β * (c : Γ(P, ⊤)) ^ 2)

include h in
lemma psiR_aux : ((pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β) ^ 2 =
    specHom (pullback.snd (kummerDoubleCover K) β ≫ α) (g : R) := by
  have : specHom (pullback.snd (kummerDoubleCover K) β ≫ α) (g : R) =
      (pullback.snd (kummerDoubleCover K) β).appTop (specHom α (g : R)) := rfl
  rw [this, mul_pow, sZ_sq, h, map_mul, map_pow, mul_comm]

/-- `P ×_{𝔾_m} D(t²) ⟶ P ×_{Spec R} {y² = g}`, `y = c s`. -/
noncomputable def psiR : ZZ (K := K) β ⟶ YYR g α :=
  pullback.lift (sqrtHom (g : R) (pullback.snd (kummerDoubleCover K) β ≫ α) _
    (psiR_aux g α β c h)) (pullback.snd _ _) (sqrtHom_coverHom _ _ _ _)

/-- The coordinate `y` on `P ×_{Spec R} {y² = g}`. -/
noncomputable def yYR : Γ(YYR g α, ⊤) := rootSec (g : R) (pullback.fst (coverHom (g : R)) α)

lemma yYR_sq : yYR g α ^ 2 = specHom (pullback.snd (coverHom (g : R)) α ≫ α) (g : R) := by
  rw [yYR, rootSec_sq _ _ (pullback.condition (f := coverHom (g : R)) (g := α))]

/-- The section `y / c` on `P ×_{Spec R} {y² = g}`. -/
noncomputable def sYR : Γ(YYR g α, ⊤) :=
  (pullback.snd (coverHom (g : R)) α).appTop ((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * yYR g α

include h in
lemma sYR_sq : sYR g α c ^ 2 = (pullback.snd (coverHom (g : R)) α).appTop (tSec β) := by
  have e0 : specHom (pullback.snd (coverHom (g : R)) α ≫ α) (g : R) =
      (pullback.snd (coverHom (g : R)) α).appTop (specHom α (g : R)) := rfl
  rw [sYR, mul_pow, yYR_sq, e0, h, ← map_pow, ← map_mul]
  congr 1
  have e : ((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * c = 1 := c.inv_mul
  calc _ = tSec β * (((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * c) ^ 2 := by ring
    _ = _ := by rw [e]; ring

include h in
lemma isUnit_sYR : IsUnit (sYR g α c) := by
  refine (isUnit_pow_iff two_ne_zero).1 ?_
  rw [sYR_sq g α β c h]
  exact (isUnit_tSec β).map _

include h in
/-- `P ×_{Spec R} {y² = g} ⟶ P ×_{𝔾_m} D(t²)`, `s = y / c`. -/
noncomputable def phiR :
    YYR g α ⟶ ZZ (K := K) β :=
  pullback.lift (toSquarePre (pullback.snd (coverHom (g : R)) α ≫ β ≫ (punctured K).ι ≫
      affineLine K ↘ Spec (.of K)) (sYR g α c) (isUnit_sYR g α β c h)) (pullback.snd _ _) (by
    rw [← cancel_mono (punctured K).ι, Category.assoc, Category.assoc, kummerDoubleCover_comp_ι,
      ← Category.assoc (toSquarePre _ _ _)]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, squareMap_over, toSquarePre_over]
      simp
    · intro i
      obtain ⟨i⟩ := i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      show (_ ≫ squareMap K).appTop (coordinate K) = _
      rw [comp_squareMap_appTop, toSquarePre_appTop, sYR_sq g α β c h]
      rfl)

@[reassoc (attr := simp)] lemma psiR_snd :
    psiR g α β c h ≫ pullback.snd (coverHom (g : R)) α = pullback.snd (kummerDoubleCover K) β :=
  pullback.lift_snd _ _ _

lemma psiR_fst : psiR g α β c h ≫ pullback.fst (coverHom (g : R)) α =
    sqrtHom (g : R) (pullback.snd (kummerDoubleCover K) β ≫ α) _ (psiR_aux g α β c h) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma phiR_snd :
    phiR g α β c h ≫ pullback.snd (kummerDoubleCover K) β = pullback.snd (coverHom (g : R)) α :=
  pullback.lift_snd _ _ _

lemma phiR_fst : phiR g α β c h ≫ pullback.fst (kummerDoubleCover K) β =
    toSquarePre (pullback.snd (coverHom (g : R)) α ≫ β ≫ (punctured K).ι ≫
      affineLine K ↘ Spec (.of K)) (sYR g α c) (isUnit_sYR g α β c h) :=
  pullback.lift_fst _ _ _

include h in
lemma psiR_phiR : psiR g α β c h ≫ phiR g α β c h = 𝟙 _ := by
  apply hom_ext_Z
  · simp
  · have e4 : (psiR g α β c h ≫ pullback.fst (coverHom (g : R)) α).appTop
        ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly (g : R)))) =
        (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := by
      rw [psiR_fst]
      exact appTop_sqrtHom_root _ _ _ _
    have e5 : (psiR g α β c h ≫ phiR g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫
        (squarePreimage K).ι).appTop (coordinate K) =
        (psiR g α β c h).appTop (sYR g α c) := by
      have : phiR g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι =
          toSquarePre (pullback.snd (coverHom (g : R)) α ≫ β ≫ (punctured K).ι ≫
            affineLine K ↘ Spec (.of K)) (sYR g α c) (isUnit_sYR g α β c h) ≫
            (squarePreimage K).ι := by rw [← Category.assoc, phiR_fst]
      rw [this, appTop_comp_apply, toSquarePre_appTop]
    rw [Category.assoc, e5, Category.id_comp, sYR, map_mul,
      appTop_snd_eq _ _ _ (psiR_snd g α β c h)]
    have e6 : (psiR g α β c h).appTop (yYR g α) =
        (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := e4
    rw [e6, ← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
    rfl

include h in
lemma phiR_psiR : phiR g α β c h ≫ psiR g α β c h = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Category.id_comp]
    apply hom_ext_sqrt (g : R)
    · rw [psiR_fst, Category.assoc, sqrtHom_coverHom, phiR_snd_assoc, pullback.condition]
    · have e1 : rootSec (g : R) (psiR g α β c h ≫ pullback.fst (coverHom (g : R)) α) =
          (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := by
        rw [psiR_fst]
        exact appTop_sqrtHom_root _ _ _ _
      have e2 : (phiR g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫
          (squarePreimage K).ι).appTop (coordinate K) = sYR g α c := by
        rw [← Category.assoc, phiR_fst, toSquarePre_appTop]
      show (phiR g α β c h).appTop (rootSec (g : R)
        (psiR g α β c h ≫ pullback.fst (coverHom (g : R)) α)) = yYR g α
      rw [e1, map_mul, appTop_snd_eq _ _ _ (phiR_snd g α β c h)]
      have e3 : (phiR g α β c h).appTop (sZ (K := K) β) = sYR g α c := e2
      rw [e3, sYR, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · simp

/-- The isomorphism of the two base-changed double covers of `P`. -/
noncomputable def covIsoR : ZZ (K := K) β ≅ YYR g α where
  hom := psiR g α β c h
  inv := phiR g α β c h
  hom_inv_id := psiR_phiR g α β c h
  inv_hom_id := phiR_psiR g α β c h

include h in
/-- **Cokernels of the unit for the covers `y² = α^* g` and `s² = β^* t` agree on `P`.** -/
theorem nonempty_inverseImage_cokernel_unit_iso_quadraticR (ℓ : ℕ) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom (g : R))).unit.app
          (ExtensionTorsor.unitSheaf (X := Spec (.of R)) ℓ))) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
          (ExtensionTorsor.unitSheaf
            (X := (punctured K).toScheme) ℓ)))) := by
  haveI : IsFinite (coverHom (g : R)) := isFinite_coverHom _
  haveI : IsFinite (kummerDoubleCover K) := by
    unfold kummerDoubleCover
    infer_instance
  obtain ⟨e1⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
    (coverHom (g : R)) α (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (ExtensionTorsor.unitSheaf (X := Spec (.of R)) ℓ)
  obtain ⟨e2⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
    (kummerDoubleCover K) β (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ)
  let c1 : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of R)) ℓ) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ) :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) α).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))) ≪≫
      ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) β).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))).symm
  let e3 := Limits.cokernel.mapIso _ _ c1
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd (coverHom (g : R)) α) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (pullback.snd (coverHom (g : R)) α)).mapIso c1)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
      (pullback.snd (coverHom (g : R)) α)).unit.naturality c1.hom).symm
  have : IsIso (covIsoR g α β c h).hom := inferInstance
  let e4 := ChowlaDraft.KummerBridge.cokernelUnitIsoOfIsIso ℓ (pullback.snd (coverHom (g : R)) α)
    (covIsoR g α β c h).hom (pullback.snd (kummerDoubleCover K) β)
    (psiR_snd g α β c h).symm
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ))
  exact ⟨e1 ≪≫ e3 ≪≫ e4 ≪≫ e2.symm⟩

end IsoR

end CoverR

end ChowlaDraft.KummerSquare

namespace ChowlaDraft

open ChowlaDraft.KummerSquare

variable {K : Type u} [Field K]

instance irreducibleSpace_punctured : IrreducibleSpace (punctured K).toScheme := by
  haveI : IsIntegral (Stacks.EtaleCohomology.Purity.affineLine K) := by
    unfold Stacks.EtaleCohomology.Purity.affineLine
    infer_instance
  haveI : Nonempty (squarePreimage K).toScheme :=
    ⟨(toSquarePre (𝟙 (Spec (.of K))) 1 isUnit_one).base (Classical.arbitrary _)⟩
  haveI : Nonempty (punctured K).toScheme := ⟨(kummerDoubleCover K).base (Classical.arbitrary _)⟩
  haveI : IsIntegral (punctured K).toScheme := inferInstance
  infer_instance

/-- **Cancellation.** A quadratic Kummer sheaf `L₀` on `𝔾_m` is (as an abelian sheaf) the forgetful
image of the cokernel `coker (Λ ⟶ π_* π⁻¹ Λ)` of the unit for the double cover `t ↦ t²`. -/
theorem nonempty_iso_forget_cokernel_unit_of_isQuadraticKummerSheaf {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (h2K : IsUnit (2 : K))
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    Nonempty (L₀ ≅ (etaleModuleForgetAb.{u, 0} (ZMod ℓ) (punctured K).toScheme).obj
      (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
        (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ)))) := by
  haveI : IsFinite (kummerDoubleCover K) := inferInstanceAs (IsFinite (squareMap K ∣_ _))
  haveI := GenPosArrangement.etale_kummerDoubleCover' h2K
  obtain ⟨e₁⟩ := hL₀
  obtain ⟨e₂⟩ := GenPosArrangement.nonempty_pushforward_constZMod_iso_biprod_forget_cokernel_unit (ℓ := ℓ)
    (kummerDoubleCover K) hℓ2
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let X := (punctured K).toScheme
  let Λ := ExtensionTorsor.unitSheaf (X := X) ℓ
  let F := etaleModuleForgetAb.{u, 0} (ZMod ℓ) X
  haveI : F.Faithful := (etaleModuleForgetAbZModFullyFaithful ℓ X).faithful
  haveI : F.Full := (etaleModuleForgetAbZModFullyFaithful ℓ X).full
  let cst : F.obj Λ ≅ constZMod X ℓ :=
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} (ZMod ℓ) X.smallEtaleTopology).app
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
  haveI : ConnectedSpace X := IrreducibleSpace.connectedSpace _
  have hcard : Nat.card (OldEnd Λ) = ℓ := by
    show Nat.card (Λ ⟶ Λ) = ℓ
    rw [Stacks.EtaleCohomology.ExtensionTorsor.natCard_hom_unitSheaf_unitSheaf,
      Stacks.EtaleCohomology.ExtensionTorsor.natCard_locallyConstant_of_connectedSpace,
      Nat.card_zmod]
  have hA : ∀ f : Λ ⟶ Λ, f = 0 ∨ IsIso f := by
    intro f
    have hfin : Finite (OldEnd Λ) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : ℓ.Prime).ne_zero)
    haveI := Fintype.ofFinite (OldEnd Λ)
    have hc : Fintype.card (OldEnd Λ) = ℓ := by
      rw [← Nat.card_eq_fintype_card]; exact hcard
    let r := (ZMod.ringEquivOfPrime (OldEnd Λ) (Fact.out : ℓ.Prime) hc).symm
    let f' : OldEnd Λ := f
    by_cases h0 : f' = 0
    · exact Or.inl h0
    · right
      have : IsUnit (r f') := by
        refine IsUnit.mk0 _ ?_
        intro h
        exact h0 (r.injective (by simpa using h))
      have hu : IsUnit f' := (MulEquiv.isUnit_map r.toMulEquiv).1 this
      exact (ChowlaDraft.OldEnd.isUnit_iff_isIso f').1 hu
  have hA' : ∀ f : constZMod X ℓ ⟶ constZMod X ℓ, f = 0 ∨ IsIso f := by
    intro f
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Λ ⟶ Λ, F.map f₀ = cst.hom ≫ f ≫ cst.inv :=
      ⟨_, F.map_preimage _⟩
    rcases hA f₀ with h0 | hi
    · left
      have : f = cst.inv ≫ F.map f₀ ≫ cst.hom := by simp [hf₀]
      rw [this, h0]; simp
    · right
      haveI := hi
      have : f = cst.inv ≫ F.map f₀ ≫ cst.hom := by simp [hf₀]
      rw [this]
      infer_instance
  obtain ⟨c⟩ := nonempty_iso_of_biprod_iso hA' (e₁.symm ≪≫ e₂)
  exact ⟨c⟩

section Mul

open ChowlaDraft.Pencil

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal

/-- The `(-1)`-part `M₀ = coker (Λ ⟶ π_* π⁻¹ Λ)` of the Kummer double cover of `𝔾_m`, as a sheaf of
`ZMod ℓ`-modules. -/
noncomputable abbrev kummerModule (K : Type u) [Field K] (ℓ : ℕ) :
    EtaleModules.{u, 0} (ZMod ℓ) (punctured K).toScheme :=
  Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
    (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ))

lemma specHom_isoSpec_hom (P : Scheme.{u}) [IsAffine P] (x : Γ(P, ⊤)) :
    specHom P.isoSpec.hom x = x := by
  have h0 : P.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(P, ⊤)).hom := Scheme.toSpecΓ_appTop _
  show P.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(P, ⊤)).inv x) = x
  rw [h0]
  exact (Scheme.ΓSpecIso Γ(P, ⊤)).inv_hom_id_apply x

open ChowlaAndTwinPrimeOverFqT in
/-- Pullback of the Kummer module of `𝔾_m` along `β : P ⟶ 𝔾_m` (`P` affine) is the Kummer sheaf of
the unit `β^* t`, transported along `P ≅ Spec Γ(P)`. -/
theorem nonempty_inverseImage_kummerModule_iso (ℓ : ℕ) (P : Scheme.{u}) [IsAffine P]
    (β : P ⟶ (punctured K).toScheme) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj (kummerModule K ℓ) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) P.isoSpec.hom).obj
        (kummerSheafN ℓ (tSec β))) := by
  let g : Γ(P, ⊤)ˣ := (isUnit_tSec β).unit
  have h : specHom P.isoSpec.hom (g : Γ(P, ⊤)) = tSec β * ((1 : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) ^ 2 := by
    rw [specHom_isoSpec_hom]; simp [g]
  obtain ⟨e⟩ := nonempty_inverseImage_cokernel_unit_iso_quadraticR g P.isoSpec.hom β 1 h ℓ
  exact ⟨e.symm⟩

open ChowlaAndTwinPrimeOverFqT in
/-- **Multiplicativity of the quadratic Kummer module**.  For an affine connected noetherian
scheme `P` over which `2` is invertible and `β, β', β'' : P ⟶ 𝔾_m` with `β''^* t = β^* t · β'^* t`,
`β''⁻¹ M₀ ≅ β⁻¹ M₀ ⊗ β'⁻¹ M₀`. -/
theorem nonempty_inverseImage_kummerModule_mul_iso (ℓ : ℕ) [Fact ℓ.Prime] (h2K : IsUnit (2 : K))
    (P : Scheme.{u}) [IsAffine P] [ConnectedSpace P] [AlgebraicGeometry.IsNoetherian P]
    (β β' β'' : P ⟶ (punctured K).toScheme) (hmul : tSec β'' = tSec β * tSec β') :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β'').obj (kummerModule K ℓ) ≅
      ((etaleModuleTensor.{u, 0} (ZMod ℓ) P).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj (kummerModule K ℓ))).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β').obj (kummerModule K ℓ))) := by
  letI := Stacks.EtaleCohomology.etaleModuleMonoidalCategory.{u, 0} (ZMod ℓ) P
  haveI : ConnectedSpace (Spec (.of Γ(P, ⊤))) := (Function.Surjective.connectedSpace (f := (Scheme.Hom.homeomorph P.isoSpec.hom))
    (Scheme.Hom.homeomorph P.isoSpec.hom).surjective
    (Scheme.Hom.homeomorph P.isoSpec.hom).continuous)
  haveI : IsLocallyNoetherian P := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  haveI : IsNoetherianRing Γ(P, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top P⟩
  haveI : IsNoetherian (Spec (.of Γ(P, ⊤))) := inferInstance
  have h2 : IsUnit (2 : Γ(P, ⊤)) := by
    have h := h2K.map (specHom (β ≫ (punctured K).ι ≫ affineLine K ↘ Spec (.of K)))
    rwa [map_ofNat] at h
  obtain ⟨e₁⟩ := nonempty_inverseImage_kummerModule_iso ℓ P β
  obtain ⟨e₂⟩ := nonempty_inverseImage_kummerModule_iso ℓ P β'
  obtain ⟨e₃⟩ := nonempty_inverseImage_kummerModule_iso ℓ P β''
  obtain ⟨m⟩ := nonempty_kummerSheafN_mul_iso (R := Γ(P, ⊤)) ℓ h2 (isUnit_tSec β) (isUnit_tSec β')
  rw [← hmul] at m
  exact ⟨e₃ ≪≫ (etaleModuleInverseImage.{u, 0} (ZMod ℓ) P.isoSpec.hom).mapIso m ≪≫
    ChowlaAndTwinPrimeOverFqT.etaleModuleInverseImageTensorIso (ZMod ℓ) P.isoSpec.hom _ _ ≪≫
    MonoidalCategory.tensorIso e₁.symm e₂.symm⟩

end Mul

end ChowlaDraft
