module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Fibre components of the canonical map `const M ⟶ g_* const M`

For `g : A ⟶ B`, a geometric point `a` of `A` and `b = a ≫ g`, the stalk at `b` of
`deckTheta g M : const M ⟶ g_* const M`, followed by the fibre component at `a`, is the
transport `M ≅ stalk_b const M → stalk_a const M ≅ M` of constant stalks.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The stalk of a constant sheaf `M` at a geometric point is `M`. -/
def constStalkIso (y : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{u + 1}) :
    (smallEtaleStalkAb y).obj (constAb X M) ≅ M :=
  Sites.constantSheafFiberIso (Scheme.pointSmallEtale y) M

/-- The unit of `constantSheafAdj` followed by the germ at the global point is the inverse of
`constStalkIso`. -/
theorem unit_germ_eq_constStalkIso_inv (y : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{u + 1}) :
    (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId X)).unit.app M ≫
      (Scheme.pointSmallEtale y).toPresheafFiber (Scheme.Etale.mk (𝟙 X))
        (Over.homMk y (Category.comp_id y)) (constAb X M).obj = (constStalkIso y M).inv := by
  rw [constantSheafAdj_unit_eq]
  exact (cancel_mono (constStalkIso y M).hom).1
    ((toSheafify_germ_comp_constantSheafFiberIso y M _ _).trans (Iso.inv_hom_id _).symm)

/-- **Stalk of `deckTheta` at a non-fixed lift**: for `g : A ⟶ B`, a geometric point `a` of `A`
and `b = a ≫ g`, the stalk at `b` of `const M ⟶ g_* const M` followed by the fibre component at `a`
is the transport of constant stalks. -/
theorem stalk_deckTheta_comp_fibreComp_const {A B : Scheme.{u}} (g : A ⟶ B)
    (M : AddCommGrpCat.{u + 1}) (a : Spec (.of Ω) ⟶ A) :
    (smallEtaleStalkAb (a ≫ g)).map (deckTheta g M) ≫ fibreComp g a rfl (constAb A M) =
      (constStalkIso (a ≫ g) M).hom ≫ (constStalkIso a M).inv := by
  set b := a ≫ g with hb
  set T : B.Etale := Scheme.Etale.mk (𝟙 B) with hT
  let w : (Scheme.pointSmallEtale b).fiber.obj T := Over.homMk b (Category.comp_id b)
  let u : (Scheme.pointSmallEtale a).fiber.obj ((smallEtaleBaseChange g).obj T) :=
    Over.homMk (pullback.lift b a (by
      change b ≫ 𝟙 B = a ≫ g
      rw [Category.comp_id])) (pullback.lift_snd _ _ _)
  have hu₁ : u.left ≫ pullback.fst T.hom g = w.left := pullback.lift_fst _ _ _
  have hu₂ : u.left ≫ pullback.snd T.hom g = a := pullback.lift_snd _ _ _
  have g₁ := germ_comp_fibreComp g rfl (constAb A M) T w u hu₁ hu₂
  have n₁ := (Scheme.pointSmallEtale b).toPresheafFiber_naturality (deckTheta g M).hom T w
  have w₁ := (Scheme.pointSmallEtale a).toPresheafFiber_w
    ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj T)) u (constAb A M).obj
  have hw : (Scheme.pointSmallEtale a).fiber.map
      ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj T)) u =
      (Over.homMk a (Category.comp_id a) : (Scheme.pointSmallEtale a).fiber.obj
        (Scheme.Etale.mk (𝟙 A))) :=
    Over.OverMorphism.ext (by
      have h1 : ((Scheme.pointSmallEtale a).fiber.map
        ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj T)) u).left ≫ 𝟙 A = a :=
        Over.w ((Scheme.pointSmallEtale a).fiber.map
        ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj T)) u)
      exact (Category.comp_id _).symm.trans (h1.trans (Category.comp_id a).symm))
  have hepi : Epi ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1}
      (isTerminalEtaleMkId B)).unit.app M ≫
      (Scheme.pointSmallEtale b).toPresheafFiber T w (constAb B M).obj) := by
    rw [unit_germ_eq_constStalkIso_inv]; exact @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv _)
  have hL : ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1}
      (isTerminalEtaleMkId B)).unit.app M ≫
      (Scheme.pointSmallEtale b).toPresheafFiber T w (constAb B M).obj) ≫
      (smallEtaleStalkAb b).map (deckTheta g M) ≫ fibreComp g a rfl (constAb A M) =
      (constStalkIso a M).inv := by
    rw [Category.assoc]
    erw [← Category.assoc ((Scheme.pointSmallEtale b).toPresheafFiber T w (constAb B M).obj), n₁]
    have step1 := (Category.assoc ((deckTheta g M).hom.app (op T)) _ _).trans
      (congrArg ((deckTheta g M).hom.app (op T) ≫ ·) g₁)
    erw [step1]
    have e := deckTheta_eps g M
    erw [← Category.assoc, e]
    unfold deckEps
    erw [Category.assoc, w₁]
    rw [hw]
    exact unit_germ_eq_constStalkIso_inv a M
  refine hepi.left_cancellation _ _ (hL.trans ?_)
  erw [unit_germ_eq_constStalkIso_inv, Iso.inv_hom_id_assoc]

/-- **Composition law of `fibreComp` along `σ` then `f` (non-fixed lifts)**: for `σ ≫ f = f` and a
lift `y` of `x`, the component at `y` of `f_*` of the identification `f_* σ_* ≅ f_*` factors as the
component of `f_*` at the lift `y ≫ σ` of `σ_* K` and the component of `σ_*` at `y`. -/
theorem stalk_map_comp_fibreComp_gen {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : X ⟶ X) (h : σ ≫ f = f)
    (K : Sheaf X.smallEtaleTopology Ab.{u + 1}) {x : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X)
    (hy : y ≫ f = x) (hy' : (y ≫ σ) ≫ f = x) :
    (smallEtaleStalkAb x).map ((smallEtalePushforwardAbComp' σ f f h.symm).hom.app K) ≫
        fibreComp f y hy K =
      fibreComp f (y ≫ σ) hy' ((smallEtalePushforwardAb σ).obj K) ≫ fibreComp σ y rfl K := by
  subst hy
  refine (Scheme.pointSmallEtale (y ≫ f)).presheafFiber_hom_ext fun W v => ?_
  set u : (Scheme.pointSmallEtale y).fiber.obj ((smallEtaleBaseChange f).obj W) :=
    (pointSmallEtaleComapFiberIso f y).hom.app W v with hu
  have hu₁ : u.left ≫ pullback.fst W.hom f = v.left :=
    pointSmallEtaleComapFiberIso_hom_app_left_fst f y W v
  have hu₂ : u.left ≫ pullback.snd W.hom f = y :=
    pointSmallEtaleComapFiberIso_hom_app_left_snd f y W v
  have hv : v.left ≫ W.hom = y ≫ f := Over.w v
  let u₁ : (Scheme.pointSmallEtale (y ≫ σ)).fiber.obj ((smallEtaleBaseChange f).obj W) :=
    Over.homMk (pullback.lift v.left (y ≫ σ) (by
      exact hv.trans hy'.symm)) (pullback.lift_snd _ _ _)
  have hu₁₁ : u₁.left ≫ pullback.fst W.hom f = v.left := pullback.lift_fst _ _ _
  have hu₁₂ : u₁.left ≫ pullback.snd W.hom f = y ≫ σ := pullback.lift_snd _ _ _
  set ι := (smallEtaleBaseChangeComp' σ f f h.symm).hom.app W with hι
  have e1 := smallEtaleBaseChangeComp'_fst_fst σ f f h.symm W
  have e2 := smallEtaleBaseChange_fst_snd σ f ι
  have e3 := smallEtaleBaseChange_w σ ι
  have k₁ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.fst ((smallEtaleBaseChange f).obj W).hom σ = u₁.left := by
    refine pullback.hom_ext ?_ ?_
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e1).trans (hu₁.trans hu₁₁.symm))
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e2).trans ?_)
      change u.left ≫ pullback.snd W.hom f ≫ σ = _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hu₂).trans hu₁₂.symm)
  have k₂ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.snd ((smallEtaleBaseChange f).obj W).hom σ = y := by
    refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e3).trans hu₂)
  have g₁ := germ_comp_fibreComp f hy' ((smallEtalePushforwardAb σ).obj K) W v u₁ hu₁₁ hu₁₂
  have g₂ := germ_comp_fibreComp f rfl K W v u hu₁ hu₂
  have g₃ := germ_comp_fibreComp σ rfl K ((smallEtaleBaseChange f).obj W) u₁ _ k₁ k₂
  have n₁ := (Scheme.pointSmallEtale (y ≫ f)).toPresheafFiber_naturality
    ((smallEtalePushforwardAbComp' σ f f h.symm).hom.app K).hom W v
  have w₁ := (Scheme.pointSmallEtale y).toPresheafFiber_w ι u K.obj
  erw [← Category.assoc, n₁, Category.assoc, g₂, ← Category.assoc, g₁, g₃]
  rw [smallEtalePushforwardAbComp'_hom_app_hom_app]
  exact w₁

/-- **The deck action permutes fibre components**: for `σ ≫ f = f` and a lift `y` of `x`, the
stalk at `x` of `deckAct f σ` followed by the component at `y` is the component at `y ≫ σ`
followed by the transport of constant stalks. -/
theorem stalk_deckAct_comp_fibreComp {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : X ⟶ X) (h : σ ≫ f = f)
    (M : AddCommGrpCat.{u + 1}) {x : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x)
    (hy' : (y ≫ σ) ≫ f = x) :
    (smallEtaleStalkAb x).map (deckAct f σ h M) ≫ fibreComp f y hy (constAb X M) =
      fibreComp f (y ≫ σ) hy' (constAb X M) ≫ (constStalkIso (y ≫ σ) M).hom ≫
        (constStalkIso y M).inv := by
  unfold deckAct
  rw [Functor.map_comp, Category.assoc, stalk_map_comp_fibreComp_gen f σ h _ y hy hy',
    ← Category.assoc, fibreComp_naturality f (y ≫ σ) hy' (deckTheta σ M), Category.assoc]
  congr 1
  exact stalk_deckTheta_comp_fibreComp_const σ M y

end ChowlaDraft.Pencil
