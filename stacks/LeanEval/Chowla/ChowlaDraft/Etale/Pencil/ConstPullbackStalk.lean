module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullback
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompConst

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalk of `pushConstSub` in fibre coordinates

For `q q' : A ⟶ B`, `ρ : B ⟶ S`, `π = q ≫ ρ = q' ≫ ρ`, a geometric point `x` of `S` and a lift `y`
of `x` along `π`, the stalk at `x` of `pushConstSub q q' ρ π`, followed by the component at `y`, is
the difference of the components of `ρ_* const` at `y ≫ q` and `y ≫ q'`, composed with the
transports of constant stalks.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Composition law of `fibreComp` along `q` then `ρ` (non-fixed lifts)**. -/
theorem stalk_map_comp_fibreComp_comp_lift {A B S : Scheme.{u}} (q : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S)
    (h : π = q ≫ ρ) (K : Sheaf A.smallEtaleTopology Ab.{u + 1}) {x : Spec (.of Ω) ⟶ S}
    (y : Spec (.of Ω) ⟶ A) (hy : y ≫ π = x) (hy' : (y ≫ q) ≫ ρ = x) :
    (smallEtaleStalkAb x).map ((smallEtalePushforwardAbComp' q ρ π h).hom.app K) ≫
        fibreComp π y hy K =
      fibreComp ρ (y ≫ q) hy' ((smallEtalePushforwardAb q).obj K) ≫ fibreComp q y rfl K := by
  subst hy
  refine (Scheme.pointSmallEtale (y ≫ π)).presheafFiber_hom_ext fun W v => ?_
  set u : (Scheme.pointSmallEtale y).fiber.obj ((smallEtaleBaseChange π).obj W) :=
    (pointSmallEtaleComapFiberIso π y).hom.app W v with hu
  have hu₁ : u.left ≫ pullback.fst W.hom π = v.left :=
    pointSmallEtaleComapFiberIso_hom_app_left_fst π y W v
  have hu₂ : u.left ≫ pullback.snd W.hom π = y :=
    pointSmallEtaleComapFiberIso_hom_app_left_snd π y W v
  have hv : v.left ≫ W.hom = y ≫ π := Over.w v
  let u₁ : (Scheme.pointSmallEtale (y ≫ q)).fiber.obj ((smallEtaleBaseChange ρ).obj W) :=
    Over.homMk (pullback.lift v.left (y ≫ q) (by
      exact hv.trans hy'.symm)) (pullback.lift_snd _ _ _)
  have hu₁₁ : u₁.left ≫ pullback.fst W.hom ρ = v.left := pullback.lift_fst _ _ _
  have hu₁₂ : u₁.left ≫ pullback.snd W.hom ρ = y ≫ q := pullback.lift_snd _ _ _
  set ι := (smallEtaleBaseChangeComp' q ρ π h).hom.app W with hι
  have e1 := smallEtaleBaseChangeComp'_fst_fst q ρ π h W
  have e2 := smallEtaleBaseChange_fst_snd q ρ ι
  have e3 := smallEtaleBaseChange_w q ι
  have k₁ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.fst ((smallEtaleBaseChange ρ).obj W).hom q = u₁.left := by
    refine pullback.hom_ext ?_ ?_
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e1).trans (hu₁.trans hu₁₁.symm))
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e2).trans ?_)
      change u.left ≫ pullback.snd W.hom π ≫ q = _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hu₂).trans hu₁₂.symm)
  have k₂ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.snd ((smallEtaleBaseChange ρ).obj W).hom q = y := by
    refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e3).trans hu₂)
  have g₁ := germ_comp_fibreComp ρ hy' ((smallEtalePushforwardAb q).obj K) W v u₁ hu₁₁ hu₁₂
  have g₂ := germ_comp_fibreComp π rfl K W v u hu₁ hu₂
  have g₃ := germ_comp_fibreComp q rfl K ((smallEtaleBaseChange ρ).obj W) u₁ _ k₁ k₂
  have n₁ := (Scheme.pointSmallEtale (y ≫ π)).toPresheafFiber_naturality
    ((smallEtalePushforwardAbComp' q ρ π h).hom.app K).hom W v
  have w₁ := (Scheme.pointSmallEtale y).toPresheafFiber_w ι u K.obj
  erw [← Category.assoc, n₁, Category.assoc, g₂, ← Category.assoc, g₁, g₃]
  rw [smallEtalePushforwardAbComp'_hom_app_hom_app]
  exact w₁

/-- **Stalk of `pushConst` in fibre coordinates**: the stalk at `x` of
`ρ_* const M ⟶ π_* const M`, followed by the component at a lift `y` of `x` along `π`, is the
component of `ρ_* const M` at `y ≫ q` followed by the transport of constant stalks. -/
theorem stalk_pushConst_comp_fibreComp {A B S : Scheme.{u}} (q : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S)
    (h : π = q ≫ ρ) (M : AddCommGrpCat.{u + 1}) {x : Spec (.of Ω) ⟶ S}
    (y : Spec (.of Ω) ⟶ A) (hy : y ≫ π = x) (hy' : (y ≫ q) ≫ ρ = x) :
    (smallEtaleStalkAb x).map (pushConst q ρ π h M) ≫ fibreComp π y hy (constAb A M) =
      fibreComp ρ (y ≫ q) hy' (constAb B M) ≫
        ((constStalkIso (y ≫ q) M).hom ≫ (constStalkIso y M).inv) := by
  unfold pushConst
  rw [Functor.map_comp, Category.assoc, stalk_map_comp_fibreComp_comp_lift q ρ π h _ y hy hy',
    ← Category.assoc, fibreComp_naturality ρ (y ≫ q) hy' (deckTheta q M), Category.assoc]
  congr 1
  exact stalk_deckTheta_comp_fibreComp_const q M y

/-- **Stalk of `pushConstSub` in fibre coordinates**: for two lifts `q`, `q'` of `π` through `ρ`,
the stalk at `x` of `pushConstSub q q' ρ π`, followed by the component at a lift `y` of `x`, is the
difference of the components of `ρ_* const M` at `y ≫ q` and `y ≫ q'`, each followed by the
transport of constant stalks `T = constStalkIso (y ≫ q) M ≪≫ (constStalkIso y M).symm`. -/
theorem stalk_pushConstSub_comp_fibreComp {A B S : Scheme.{u}} (q q' : A ⟶ B) (ρ : B ⟶ S)
    (π : A ⟶ S) (h : π = q ≫ ρ) (h' : π = q' ≫ ρ) (M : AddCommGrpCat.{u + 1})
    {x : Spec (.of Ω) ⟶ S} (y : Spec (.of Ω) ⟶ A) (hy : y ≫ π = x) (hq : (y ≫ q) ≫ ρ = x)
    (hq' : (y ≫ q') ≫ ρ = x) :
    (smallEtaleStalkAb x).map (pushConstSub q q' ρ π h h' M) ≫ fibreComp π y hy (constAb A M) =
      fibreComp ρ (y ≫ q) hq (constAb B M) ≫
          ((constStalkIso (y ≫ q) M).hom ≫ (constStalkIso y M).inv) -
        fibreComp ρ (y ≫ q') hq' (constAb B M) ≫
          ((constStalkIso (y ≫ q') M).hom ≫ (constStalkIso y M).inv) := by
  unfold pushConstSub
  rw [Functor.map_sub, Preadditive.sub_comp, stalk_pushConst_comp_fibreComp q ρ π h M y hy hq,
    stalk_pushConst_comp_fibreComp q' ρ π h' M y hy hq']

/-- **Stalk of the module-side comparison**: for `g : Y ⟶ T` and a geometric point `y` of `Y`,
the stalk at `y ≫ g` of the (forgotten) unit `Λ ⟶ g_* g⁻¹ Λ`, followed by the fibre component at `y`
and the stalk at `y` of `forgetInvImageIso`, is the transport of constant stalks (after
`forgetConstIso`). -/
theorem stalk_forget_unit_comp_fibreComp_forgetInvImageIso (N : ℕ) {Y T : Scheme.{u}}
    (g : Y ⟶ T) (y : Spec (.of Ω) ⟶ Y) :
    (smallEtaleStalkAb (y ≫ g)).map ((etaleModuleForgetAb (ZMod N) T).map
        ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) g).unit.app
          (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T))) ≫
      fibreComp g y rfl ((etaleModuleForgetAb (ZMod N) Y).obj
        ((etaleModuleInverseImage (ZMod N) g).obj (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T)))
      ≫ (smallEtaleStalkAb y).map (forgetInvImageIso N g).hom =
    (smallEtaleStalkAb (y ≫ g)).map (forgetConstIso N T).hom ≫
      (constStalkIso (y ≫ g) (zmodAb N)).hom ≫ (constStalkIso y (zmodAb N)).inv := by
  have nat := fibreComp_naturality g y rfl (forgetInvImageIso N g).hom
  erw [← nat, ← Category.assoc, ← Functor.map_comp, forget_unit_forgetInvImageIso,
    Functor.map_comp, Category.assoc]
  erw [stalk_deckTheta_comp_fibreComp_const]

end ChowlaDraft.Pencil
