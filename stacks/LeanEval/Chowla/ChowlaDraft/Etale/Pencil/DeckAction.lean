module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompInjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SpecializationMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleBaseChangePasting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StalkSectionsStrictHenselization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Deck action on `f_* Λ`

For `f : X ⟶ Y` and `σ : X ⟶ X` with `σ ≫ f = f`, the group-like action of `σ` on the abelian sheaf
`f_* (const M)` on the small étale site of `Y`, functorial in `M`, built from the canonical map
`const M ⟶ σ_* const M` (adjoint, along `const ⊣ Γ`, to the restriction map of the unit).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

section General

variable {A B C : Scheme.{u}}

/-- The constant abelian sheaf on the small étale site. -/
abbrev constAb (X : Scheme.{u}) (M : AddCommGrpCat.{u + 1}) : Sheaf X.smallEtaleTopology Ab.{u + 1} :=
  (constantSheaf X.smallEtaleTopology Ab.{u + 1}).obj M

/-- The section `M ⟶ (g_* const M)(1)`: unit of `const ⊣ Γ` followed by restriction. -/
def deckEps (g : A ⟶ B) (M : AddCommGrpCat.{u + 1}) :
    M ⟶ ((smallEtalePushforwardAb g).obj (constAb A M)).obj.obj
      (op (Scheme.Etale.mk (𝟙 B))) :=
  (constantSheafAdj A.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId A)).unit.app M ≫
    (constAb A M).obj.map (op ((isTerminalEtaleMkId A).from
      ((smallEtaleBaseChange g).obj (Scheme.Etale.mk (𝟙 B)))))

/-- The canonical map `const M ⟶ g_* const M`. -/
def deckTheta (g : A ⟶ B) (M : AddCommGrpCat.{u + 1}) :
    constAb B M ⟶ (smallEtalePushforwardAb g).obj (constAb A M) :=
  ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId B)).homEquiv M _).symm
    (deckEps g M)

lemma deckTheta_eps (g : A ⟶ B) (M : AddCommGrpCat.{u + 1}) :
    (constantSheafAdj B.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId B)).unit.app M ≫
      (deckTheta g M).hom.app (op (Scheme.Etale.mk (𝟙 B))) = deckEps g M :=
  by
  have h := ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1}
      (isTerminalEtaleMkId B)).homEquiv M ((smallEtalePushforwardAb g).obj (constAb A M))).apply_symm_apply
      (deckEps g M)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- Cocycle identity for the canonical maps `const M ⟶ g_* const M`. -/
lemma deckTheta_comp (σ : A ⟶ B) (τ : B ⟶ C) (ρ : A ⟶ C) (hρ : ρ = σ ≫ τ)
    (M : AddCommGrpCat.{u + 1}) :
    deckTheta ρ M = deckTheta τ M ≫ (smallEtalePushforwardAb τ).map (deckTheta σ M) ≫
      (smallEtalePushforwardAbComp' σ τ ρ hρ).hom.app (constAb A M) := by
  refine ((constantSheafAdj C.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId C)).homEquiv M
    _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change _ ≫ (deckTheta ρ M).hom.app _ = _ ≫ ((deckTheta τ M).hom.app _ ≫
    (deckTheta σ M).hom.app (op ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C)))) ≫
    _)
  rw [deckTheta_eps ρ M]
  erw [← Category.assoc, deckTheta_eps τ M]
  rw [ smallEtalePushforwardAbComp'_hom_app_hom_app]
  have hn := (deckTheta σ M).hom.naturality
    (op ((isTerminalEtaleMkId B).from ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C)))))
  have step1 : deckEps τ M ≫ (deckTheta σ M).hom.app
      (op ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C)))) =
      deckEps σ M ≫ ((smallEtalePushforwardAb σ).obj (constAb A M)).obj.map
        (op ((isTerminalEtaleMkId B).from
          ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C))))) := by
    have h1 := deckTheta_eps σ M
    calc _ = (constantSheafAdj B.smallEtaleTopology Ab.{u + 1}
          (isTerminalEtaleMkId B)).unit.app M ≫ ((constAb B M).obj.map (op ((isTerminalEtaleMkId B).from
            ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C))))) ≫ (deckTheta σ M).hom.app
          (op ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C))))) := Category.assoc _ _ _
      _ = _ ≫ ((deckTheta σ M).hom.app (op (Scheme.Etale.mk (𝟙 B))) ≫
          ((smallEtalePushforwardAb σ).obj (constAb A M)).obj.map
        (op ((isTerminalEtaleMkId B).from
          ((smallEtaleBaseChange τ).obj (Scheme.Etale.mk (𝟙 C)))))) := congrArg _ hn
      _ = _ := by rw [← Category.assoc, h1]
  erw [← Category.assoc, step1, Category.assoc]
  simp only [deckEps, Category.assoc, ← Functor.map_comp]
  generalize (constantSheafAdj A.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId A)).unit.app M = u
  erw [Category.assoc]
  refine congrArg (u ≫ ·) ?_
  erw [← Functor.map_comp_assoc, ← Functor.map_comp]
  refine congrArg _ (congrArg Quiver.Hom.op ?_)
  exact (isTerminalEtaleMkId A).hom_ext _ _

lemma deckTheta_id (A : Scheme.{u}) (M : AddCommGrpCat.{u + 1}) :
    deckTheta (𝟙 A) M ≫ (smallEtalePushforwardAbIdOf (𝟙 A) rfl).hom.app (constAb A M) =
      𝟙 _ := by
  refine ((constantSheafAdj A.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId A)).homEquiv M
    _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change _ ≫ ((deckTheta (𝟙 A) M).hom.app _ ≫ ((smallEtalePushforwardAbIdOf (𝟙 A) rfl).hom.app
    (constAb A M)).hom.app _) = _ ≫ (𝟙 _ : constAb A M ⟶ constAb A M).hom.app _
  erw [← Category.assoc _ ((deckTheta (𝟙 A) M).hom.app _), deckTheta_eps]
  rw [smallEtalePushforwardAbIdOf_hom_app_hom_app]
  erw [deckEps, Category.assoc, ← Functor.map_comp]
  have h0 : (smallEtaleBaseChangeIdOf (𝟙 A) rfl).inv.app (Scheme.Etale.mk (𝟙 A)) ≫
      (isTerminalEtaleMkId A).from ((smallEtaleBaseChange (𝟙 A)).obj
        (Scheme.Etale.mk (𝟙 A))) = 𝟙 _ := (isTerminalEtaleMkId A).hom_ext _ _
  refine (congrArg _ ?_).trans (Category.comp_id _)
  show _ = 𝟙 _
  erw [← op_comp, h0, op_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Naturality of `deckTheta` in the coefficients. -/
lemma deckTheta_naturality (g : A ⟶ B) {M M' : AddCommGrpCat.{u + 1}} (k : M ⟶ M') :
    (constantSheaf B.smallEtaleTopology Ab.{u + 1}).map k ≫ deckTheta g M' =
      deckTheta g M ≫ (smallEtalePushforwardAb g).map
        ((constantSheaf A.smallEtaleTopology Ab.{u + 1}).map k) := by
  refine ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId B)).homEquiv M
    _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold deckTheta
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hu := (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
    (isTerminalEtaleMkId A)).unit.naturality k
  have hc := ((constantSheaf A.smallEtaleTopology Ab.{u + 1}).map k).hom.naturality
    (op ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj (Scheme.Etale.mk (𝟙 B)))))
  unfold deckEps
  generalize (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
    (isTerminalEtaleMkId A)).unit.app M = u at hu ⊢
  generalize (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
    (isTerminalEtaleMkId A)).unit.app M' = u' at hu ⊢
  erw [← Category.assoc k, hu, Category.assoc, Category.assoc]
  exact congrArg _ hc.symm

end General

section Action

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The deck action** of `σ` (with `σ ≫ f = f`) on `f_* const M`: `f_*` of the canonical map
`const M ⟶ σ_* const M`, followed by `f_* σ_* ≅ (σ ≫ f)_* = f_*`. -/
def deckAct (σ : X ⟶ X) (h : σ ≫ f = f) (M : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb f).obj (constAb X M) ⟶ (smallEtalePushforwardAb f).obj (constAb X M) :=
  (smallEtalePushforwardAb f).map (deckTheta σ M) ≫
    (smallEtalePushforwardAbComp' σ f f h.symm).hom.app (constAb X M)

/-- The deck action of the identity is the identity. -/
theorem deckAct_id (h : 𝟙 X ≫ f = f) (M : AddCommGrpCat.{u + 1}) :
    deckAct f (𝟙 X) h M = 𝟙 _ := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  have key := congrArg (fun z => z.hom.app (op ((smallEtaleBaseChange f).obj U.unop)))
    (deckTheta_id X M)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at key
  rw [smallEtalePushforwardAbIdOf_hom_app_hom_app] at key
  change _ ≫ _ = _
  erw [smallEtalePushforwardAbComp'_hom_app_hom_app, smallEtaleBaseChangeComp'_id_left_hom_app]
  exact key

/-- The deck action of a composite is the composite of the deck actions (in the reverse order). -/
theorem deckAct_comp (σ τ ρ : X ⟶ X) (hρ : ρ = σ ≫ τ) (hσ : σ ≫ f = f) (hτ : τ ≫ f = f)
    (hρf : ρ ≫ f = f) (M : AddCommGrpCat.{u + 1}) :
    deckAct f ρ hρf M = deckAct f τ hτ M ≫ deckAct f σ hσ M := by
  have h1 := smallEtalePushforwardAbComp'_assoc_app σ τ f ρ hρ f hτ.symm f hρf.symm hσ.symm
    (constAb X M)
  have h2 : (smallEtalePushforwardAb f).map ((smallEtalePushforwardAb τ).map (deckTheta σ M)) ≫
      (smallEtalePushforwardAbComp' τ f f hτ.symm).hom.app ((smallEtalePushforwardAb σ).obj
        (constAb X M)) = (smallEtalePushforwardAbComp' τ f f hτ.symm).hom.app (constAb X M) ≫
        (smallEtalePushforwardAb f).map (deckTheta σ M) :=
    (smallEtalePushforwardAbComp' τ f f hτ.symm).hom.naturality (deckTheta σ M)
  unfold deckAct
  rw [deckTheta_comp σ τ ρ hρ M]
  simp only [Functor.map_comp, Category.assoc]
  rw [h1, reassoc_of% h2]

/-- The deck action is natural in the coefficients. -/
theorem deckAct_naturality (σ : X ⟶ X) (h : σ ≫ f = f) {M M' : AddCommGrpCat.{u + 1}}
    (k : M ⟶ M') :
    deckAct f σ h M ≫ (smallEtalePushforwardAb f).map
        ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).map k) =
      (smallEtalePushforwardAb f).map ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).map k) ≫
        deckAct f σ h M' := by
  have h2 : (smallEtalePushforwardAb f).map ((smallEtalePushforwardAb σ).map
      ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).map k)) ≫
      (smallEtalePushforwardAbComp' σ f f h.symm).hom.app (constAb X M') =
      (smallEtalePushforwardAbComp' σ f f h.symm).hom.app (constAb X M) ≫
        (smallEtalePushforwardAb f).map ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).map k) :=
    (smallEtalePushforwardAbComp' σ f f h.symm).hom.naturality
      ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).map k)
  unfold deckAct
  rw [Category.assoc, ← h2, ← Category.assoc, ← Functor.map_comp, ← deckTheta_naturality σ k,
    Functor.map_comp, Category.assoc]

end Action

section StalkFixed

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The component at a lift `y` (`y ≫ f = x`) of a geometric point `x` of `Y` of the stalk of
`f_* F` at `x`: the stalk of the counit `f⁻¹ f_* F ⟶ F` at `y`, after the identification of the
stalk of `f⁻¹ f_* F` at `y` with the stalk of `f_* F` at `y ≫ f = x`. -/
def fibreComp {x : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x)
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb f).obj F) ⟶ (smallEtaleStalkAb y).obj F :=
  (smallEtaleStalkAbCongr hy.symm).hom.app _ ≫ (smallEtaleStalkPullbackAbIso f y).inv.app _ ≫
    (smallEtaleStalkAb y).map ((smallEtaleAdjunctionAb f).counit.app F)

/-- Naturality of `fibreComp` in the sheaf. -/
theorem fibreComp_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {x : Spec (.of Ω) ⟶ Y}
    (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x) {F F' : Sheaf X.smallEtaleTopology Ab.{u + 1}}
    (φ : F ⟶ F') :
    (smallEtaleStalkAb x).map ((smallEtalePushforwardAb f).map φ) ≫ fibreComp f y hy F' =
      fibreComp f y hy F ≫ (smallEtaleStalkAb y).map φ := by
  have c1 := (smallEtaleStalkAbCongr hy.symm).hom.naturality ((smallEtalePushforwardAb f).map φ)
  have c2 := (smallEtaleStalkPullbackAbIso f y).inv.naturality ((smallEtalePushforwardAb f).map φ)
  have c3 := (smallEtaleAdjunctionAb f).counit.naturality φ
  unfold fibreComp
  rw [reassoc_of% c1]
  rw [reassoc_of% c2, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (congrArg _ (congrArg (smallEtaleStalkAb y).map c3))

/-- **`fibreComp` on germs.** The component at a lift `a` of the germ at `b = a ≫ g` of a section
`s` of `g_* F` over `W` is the germ at a lift `u` of `a` to `g⁻¹ W` of the same section, read as a
section of `F` over `g⁻¹ W`. -/
theorem germ_comp_fibreComp {A B : Scheme.{u}} (g : A ⟶ B) {a : Spec (.of Ω) ⟶ A}
    {b : Spec (.of Ω) ⟶ B} (hab : a ≫ g = b) (F : Sheaf A.smallEtaleTopology Ab.{u + 1})
    (W : B.Etale) (v : (Scheme.pointSmallEtale b).fiber.obj W)
    (u : (Scheme.pointSmallEtale a).fiber.obj ((smallEtaleBaseChange g).obj W))
    (hu₁ : u.left ≫ pullback.fst W.hom g = v.left) (hu₂ : u.left ≫ pullback.snd W.hom g = a) :
    (Scheme.pointSmallEtale b).toPresheafFiber W v ((smallEtalePushforwardAb g).obj F).obj ≫
        fibreComp g a hab F =
      (Scheme.pointSmallEtale a).toPresheafFiber _ u F.obj := by
  subst hab
  have h1 := toPresheafFiber_comp_smallEtaleStalkPullbackAbIso_inv_of_proj g a
    ((smallEtalePushforwardAb g).obj F) W v u hu₁ hu₂
  have h2 := (Scheme.pointSmallEtale a).toPresheafFiber_naturality
    ((smallEtaleAdjunctionAb g).counit.app F).hom ((smallEtaleBaseChange g).obj W) u
  have h3 : ((smallEtaleAdjunctionAb g).unit.app ((smallEtalePushforwardAb g).obj F)).hom.app
      (op W) ≫ ((smallEtaleAdjunctionAb g).counit.app F).hom.app
        (op ((smallEtaleBaseChange g).obj W)) = 𝟙 _ :=
    congrArg (fun z => z.hom.app (op W))
      ((smallEtaleAdjunctionAb g).right_triangle_components F)
  unfold fibreComp
  have h4 : (smallEtaleStalkAbCongr (rfl : a ≫ g = a ≫ g)).hom.app ((smallEtalePushforwardAb g).obj F) = 𝟙 _ := rfl
  rw [h4, Category.id_comp]
  erw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, h3, Category.id_comp]
  rfl

/-- Compatibility of the fibre component with the identification `f_* σ_* ≅ (σ ≫ f)_* = f_*`: at a
lift `y` fixed by `σ`, the component of `f_*` of a sheaf factors through the one of `σ_*`. -/
theorem stalk_map_comp_fibreComp {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : X ⟶ X) (h : σ ≫ f = f)
    (K : Sheaf X.smallEtaleTopology Ab.{u + 1}) {x : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X)
    (hy : y ≫ f = x) (hσ : y ≫ σ = y) :
    (smallEtaleStalkAb x).map ((smallEtalePushforwardAbComp' σ f f h.symm).hom.app K) ≫
        fibreComp f y hy K =
      fibreComp f y hy ((smallEtalePushforwardAb σ).obj K) ≫ fibreComp σ y hσ K := by
  subst hy
  refine (Scheme.pointSmallEtale (y ≫ f)).presheafFiber_hom_ext fun W v => ?_
  set u : (Scheme.pointSmallEtale y).fiber.obj ((smallEtaleBaseChange f).obj W) :=
    (pointSmallEtaleComapFiberIso f y).hom.app W v with hu
  have hu₁ : u.left ≫ pullback.fst W.hom f = v.left :=
    pointSmallEtaleComapFiberIso_hom_app_left_fst f y W v
  have hu₂ : u.left ≫ pullback.snd W.hom f = y :=
    pointSmallEtaleComapFiberIso_hom_app_left_snd f y W v
  set ι := (smallEtaleBaseChangeComp' σ f f h.symm).hom.app W with hι
  have e1 := smallEtaleBaseChangeComp'_fst_fst σ f f h.symm W
  have e2 := smallEtaleBaseChange_fst_snd σ f ι
  have e3 := smallEtaleBaseChange_w σ ι
  have k₁ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.fst ((smallEtaleBaseChange f).obj W).hom σ = u.left := by
    refine pullback.hom_ext ?_ ?_
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      exact (Category.assoc _ _ _).trans (congrArg (u.left ≫ ·) e1)
    · change (u.left ≫ ι.left) ≫ _ ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e2).trans ?_)
      change u.left ≫ pullback.snd W.hom f ≫ σ = u.left ≫ pullback.snd W.hom f
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hu₂).trans (hσ.trans hu₂.symm))
  have k₂ : ((Scheme.pointSmallEtale y).fiber.map ι u).left ≫
      pullback.snd ((smallEtaleBaseChange f).obj W).hom σ = y := by
    refine (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) e3).trans hu₂)
  have g₁ := germ_comp_fibreComp f rfl ((smallEtalePushforwardAb σ).obj K) W v u hu₁ hu₂
  have g₂ := germ_comp_fibreComp f rfl K W v u hu₁ hu₂
  have g₃ := germ_comp_fibreComp σ hσ K ((smallEtaleBaseChange f).obj W) u _ k₁ k₂
  have n₁ := (Scheme.pointSmallEtale (y ≫ f)).toPresheafFiber_naturality
    ((smallEtalePushforwardAbComp' σ f f h.symm).hom.app K).hom W v
  have w₁ := (Scheme.pointSmallEtale y).toPresheafFiber_w ι u K.obj
  erw [← Category.assoc, n₁, Category.assoc, g₂, ← Category.assoc, g₁, g₃]
  rw [smallEtalePushforwardAbComp'_hom_app_hom_app]
  exact w₁

omit [IsSepClosed Ω] in
/-- The unit of `constantSheafAdj` is the sheafification map at the terminal object. -/
theorem constantSheafAdj_unit_eq {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {D : Type*} [Category* D] [HasWeakSheafify J D] [HasColimitsOfShape Cᵒᵖ D] {T : C}
    (hT : IsTerminal T) (M : D) :
    (constantSheafAdj J D hT).unit.app M =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op T) := by
  simp [constantSheafAdj]
  exact rfl

/-- The germ of a constant section (the image of an element of `M` under sheafification) at a
geometric point is the inverse of the identification of the stalk with `M`; in particular it is
epi. -/
theorem toSheafify_germ_comp_constantSheafFiberIso (y : Spec (.of Ω) ⟶ X)
    (M : AddCommGrpCat.{u + 1}) (W : X.Etale) (w : (Scheme.pointSmallEtale y).fiber.obj W) :
    (toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app (op W) ≫
      (Scheme.pointSmallEtale y).toPresheafFiber W w
        (sheafify X.smallEtaleTopology ((Functor.const _).obj M)) ≫
        (Sites.constantSheafFiberIso (Scheme.pointSmallEtale y) M).hom = 𝟙 M := by
  have h1 := (Scheme.pointSmallEtale y).toPresheafFiber_naturality
    (toSheafify X.smallEtaleTopology ((Functor.const _).obj M)) W w
  have h2 := Sites.presheafFiber_map_toSheafify_comp_constantSheafFiberIso
    (Scheme.pointSmallEtale y) M
  have h3 := Sites.constantPresheafFiberIso_ι (Scheme.pointSmallEtale y) M W w
  rw [← Category.assoc, ← h1, Category.assoc, h2, h3]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The stalk at a fixed geometric point `y` of the canonical map `const M ⟶ σ_* const M`, followed
by the component of `σ_*` at `y`, is the identity. -/
theorem stalk_deckTheta_comp_fibreComp {X : Scheme.{u}} (σ : X ⟶ X) (M : AddCommGrpCat.{u + 1})
    (y : Spec (.of Ω) ⟶ X) (hσ : y ≫ σ = y) :
    (smallEtaleStalkAb y).map (deckTheta σ M) ≫ fibreComp σ y hσ (constAb X M) = 𝟙 _ := by
  set T : X.Etale := Scheme.Etale.mk (𝟙 X) with hT
  let w : (Scheme.pointSmallEtale y).fiber.obj T := Over.homMk y (Category.comp_id y)
  let u : (Scheme.pointSmallEtale y).fiber.obj ((smallEtaleBaseChange σ).obj T) :=
    Over.homMk (pullback.lift y y (by
      change y ≫ 𝟙 X = y ≫ σ
      rw [Category.comp_id, hσ])) (pullback.lift_snd _ _ _)
  have hu₁ : u.left ≫ pullback.fst T.hom σ = w.left := pullback.lift_fst _ _ _
  have hu₂ : u.left ≫ pullback.snd T.hom σ = y := pullback.lift_snd _ _ _
  have hγ := toSheafify_germ_comp_constantSheafFiberIso y M T w
  have g₁ := germ_comp_fibreComp σ hσ (constAb X M) T w u hu₁ hu₂
  have n₁ := (Scheme.pointSmallEtale y).toPresheafFiber_naturality (deckTheta σ M).hom T w
  have w₁ := (Scheme.pointSmallEtale y).toPresheafFiber_w
    ((isTerminalEtaleMkId X).from ((smallEtaleBaseChange σ).obj T)) u (constAb X M).obj
  have hw : (Scheme.pointSmallEtale y).fiber.map
      ((isTerminalEtaleMkId X).from ((smallEtaleBaseChange σ).obj T)) u = w :=
    Over.OverMorphism.ext (by
      have h1 : ((Scheme.pointSmallEtale y).fiber.map
        ((isTerminalEtaleMkId X).from ((smallEtaleBaseChange σ).obj T)) u).left ≫ 𝟙 X = y :=
        Over.w ((Scheme.pointSmallEtale y).fiber.map
        ((isTerminalEtaleMkId X).from ((smallEtaleBaseChange σ).obj T)) u)
      have h2 : w.left ≫ 𝟙 X = y := Over.w w
      exact (Category.comp_id _).symm.trans (h1.trans (h2.symm.trans (Category.comp_id _))))
  have hepi : IsIso ((toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app (op T) ≫
      (Scheme.pointSmallEtale y).toPresheafFiber T w
        (sheafify X.smallEtaleTopology ((Functor.const _).obj M))) := by
    have : (toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app (op T) ≫
      (Scheme.pointSmallEtale y).toPresheafFiber T w
        (sheafify X.smallEtaleTopology ((Functor.const _).obj M)) =
        (Sites.constantSheafFiberIso (Scheme.pointSmallEtale y) M).inv :=
      (cancel_mono (Sites.constantSheafFiberIso (Scheme.pointSmallEtale y) M).hom).1
        (hγ.trans (Iso.inv_hom_id _).symm)
    rw [this]; infer_instance
  have key : ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId X)).unit.app M ≫
      (Scheme.pointSmallEtale y).toPresheafFiber T w (constAb X M).obj) ≫
      (smallEtaleStalkAb y).map (deckTheta σ M) ≫ fibreComp σ y hσ (constAb X M) =
      (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId X)).unit.app M ≫
      (Scheme.pointSmallEtale y).toPresheafFiber T w (constAb X M).obj := by
    rw [Category.assoc]
    erw [← Category.assoc ((Scheme.pointSmallEtale y).toPresheafFiber T w (constAb X M).obj), n₁]
    have step1 := (Category.assoc ((deckTheta σ M).hom.app (op T)) _ _).trans
      (congrArg ((deckTheta σ M).hom.app (op T) ≫ ·) g₁)
    erw [step1]
    have e := deckTheta_eps σ M
    erw [← Category.assoc, e]
    unfold deckEps
    erw [Category.assoc, w₁]
    rw [hw]
    rfl
  have hepi' : Epi ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1}
      (isTerminalEtaleMkId X)).unit.app M ≫
      (Scheme.pointSmallEtale y).toPresheafFiber T w (constAb X M).obj) := by
    rw [constantSheafAdj_unit_eq]
    exact @IsIso.epi_of_iso _ _ _ _ _ hepi
  exact hepi'.left_cancellation _ _ (key.trans (Category.comp_id _).symm)

/-- **Joint injectivity of the fibre components** (Stacks 03QP, injective half): for `f` finite,
an element of the stalk of `f_* F` at a geometric point `x` is determined by its components at
the lifts `y` of `x`.  Needs `Ω` algebraically closed (LEAD: false for `Ω` separably closed non-perfect —
purely inseparable `f` can have no `Ω`-lifts at all).  (Stacks 03QP.) -/
theorem fibreComp_jointly_injective [IsAlgClosed Ω] [IsFinite f] {x : Spec (.of Ω) ⟶ Y}
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1})
    (a b : (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb f).obj F))
    (h : ∀ (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x),
      (fibreComp f y hy F).hom a = (fibreComp f y hy F).hom b) : a = b := by
  have hinj := (bijective_etalePushforwardFiberMaps f x F).1
  have key : ∀ (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x),
      fibreComp f y hy F = ChowlaDraft.PointAux.pushforwardFiberMap (smallEtaleBaseChange f)
        (etaleBaseChangeFiberMap f y x hy) F := by
    intro y hy
    refine (Scheme.pointSmallEtale x).presheafFiber_hom_ext fun W v => ?_
    exact (germ_comp_fibreComp f hy F W v ((etaleBaseChangeFiberMap f y x hy).app W v)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
      (ChowlaDraft.PointAux.toPresheafFiber_pushforwardFiberMap (smallEtaleBaseChange f)
        (etaleBaseChangeFiberMap f y x hy) F W v).symm
  refine hinj (funext fun t => ?_)
  have := h t.1 t.2
  rwa [key] at this

/-- The component at a lift `y` fixed by `σ` is invariant under the deck action. -/
theorem fibreComp_deckAct (σ : X ⟶ X) (h : σ ≫ f = f) (M : AddCommGrpCat.{u + 1})
    {x : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x) (hσ : y ≫ σ = y) :
    (smallEtaleStalkAb x).map (deckAct f σ h M) ≫ fibreComp f y hy (constAb X M) =
      fibreComp f y hy (constAb X M) := by
  unfold deckAct
  rw [Functor.map_comp, Category.assoc, stalk_map_comp_fibreComp f σ h (constAb X M) y hy hσ,
    ← Category.assoc, fibreComp_naturality f y hy (deckTheta σ M), Category.assoc,
    stalk_deckTheta_comp_fibreComp σ M y hσ, Category.comp_id]

/-- **The stalk of the deck action is trivial when `σ` fixes every geometric point of the fibre.** -/
theorem stalk_deckAct_eq_id [IsAlgClosed Ω] [IsFinite f] (σ : X ⟶ X) (h : σ ≫ f = f) (M : AddCommGrpCat.{u + 1})
    (x : Spec (.of Ω) ⟶ Y) (hfix : ∀ y : Spec (.of Ω) ⟶ X, y ≫ f = x → y ≫ σ = y) :
    (smallEtaleStalkAb x).map (deckAct f σ h M) = 𝟙 _ := by
  ext a
  refine fibreComp_jointly_injective f _ _ _ fun y hy => ?_
  have := fibreComp_deckAct f σ h M y hy (hfix y hy)
  exact congrArg (fun k => k.hom a) this

end StalkFixed

section CoordSign

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The `R`-algebra automorphism `x_i ↦ -x_i` of `R[x_1, …, x_r]`. -/
def signAlgHom (i : Fin r) : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval fun j => if j = i then -MvPolynomial.X i else MvPolynomial.X j

/-- The coordinate sign change `σ_i : x_i ↦ -x_i` of `𝔸^r_R`. -/
def signChange (i : Fin r) :
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (signAlgHom R r i).toRingHom)

private lemma spec_comp_alg (a b : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) =
      Spec.map (CommRingCat.ofHom (a.comp b).toRingHom) := by
  rw [← Spec.map_comp]; congr 1

private lemma spec_alg_ext (a b : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R)
    (h : a = b) :
    Spec.map (CommRingCat.ofHom a.toRingHom) = Spec.map (CommRingCat.ofHom b.toRingHom) := by
  rw [h]

lemma signAlgHom_apply (i j : Fin r) :
    signAlgHom R r i (MvPolynomial.X j) =
      if j = i then -MvPolynomial.X i else MvPolynomial.X j := by
  simp [signAlgHom]

/-- `σ_i ≫ π = π` for the squaring map `π = coordSquare`. -/
theorem signChange_comp_coordSquare (i : Fin r) :
    signChange R r i ≫ coordSquare R r = coordSquare R r := by
  unfold signChange coordSquare
  rw [spec_comp_alg]
  refine spec_alg_ext R r _ _ (MvPolynomial.algHom_ext fun j => ?_)
  by_cases h : j = i <;> simp [signAlgHom_apply, h, neg_sq]

/-- `σ_i ≫ σ_i = 𝟙`. -/
theorem signChange_comp_self (i : Fin r) : signChange R r i ≫ signChange R r i = 𝟙 _ := by
  unfold signChange
  rw [spec_comp_alg, ← Spec.map_id]
  refine spec_alg_ext R r _ (AlgHom.id R _) (MvPolynomial.algHom_ext fun j => ?_)
  by_cases h : j = i <;> simp [signAlgHom_apply, h]

/-- `σ_i ≫ σ_j = σ_j ≫ σ_i`. -/
theorem signChange_comm (i j : Fin r) :
    signChange R r i ≫ signChange R r j = signChange R r j ≫ signChange R r i := by
  unfold signChange
  rw [spec_comp_alg, spec_comp_alg]
  refine spec_alg_ext R r _ _ (MvPolynomial.algHom_ext fun k => ?_)
  simp only [AlgHom.comp_apply, signAlgHom_apply]
  split_ifs <;> simp_all [signAlgHom_apply]

/-- The involution `s_i` of `π_* const M` (`π = coordSquare`) induced by the sign change `σ_i`. -/
def signAct (i : Fin r) (M : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb (coordSquare R r)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) M) ⟶
    (smallEtalePushforwardAb (coordSquare R r)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) M) :=
  deckAct (coordSquare R r) (signChange R r i) (signChange_comp_coordSquare R r i) M

/-- `s_i ∘ s_i = id`. -/
theorem signAct_signAct (i : Fin r) (M : AddCommGrpCat.{u + 1}) :
    signAct R r i M ≫ signAct R r i M = 𝟙 _ := by
  have := deckAct_comp (coordSquare R r) (signChange R r i) (signChange R r i) (𝟙 _)
    (signChange_comp_self R r i).symm (signChange_comp_coordSquare R r i)
    (signChange_comp_coordSquare R r i) (by simp) M
  rw [deckAct_id] at this
  exact this.symm

/-- The involutions `s_i`, `s_j` commute. -/
theorem signAct_comm (i j : Fin r) (M : AddCommGrpCat.{u + 1}) :
    signAct R r i M ≫ signAct R r j M = signAct R r j M ≫ signAct R r i M := by
  have h1 := deckAct_comp (coordSquare R r) (signChange R r i) (signChange R r j)
    (signChange R r i ≫ signChange R r j) rfl (signChange_comp_coordSquare R r i)
    (signChange_comp_coordSquare R r j) (by simp [signChange_comp_coordSquare]) M
  have h2 := deckAct_comp (coordSquare R r) (signChange R r j) (signChange R r i)
    (signChange R r i ≫ signChange R r j) (signChange_comm R r i j)
    (signChange_comp_coordSquare R r j) (signChange_comp_coordSquare R r i)
    (by simp [signChange_comp_coordSquare]) M
  exact h2.symm.trans h1

/-- `s_i` is natural in the coefficients. -/
theorem signAct_naturality (i : Fin r) {M M' : AddCommGrpCat.{u + 1}} (k : M ⟶ M') :
    signAct R r i M ≫ (smallEtalePushforwardAb (coordSquare R r)).map
        ((constantSheaf _ Ab.{u + 1}).map k) =
      (smallEtalePushforwardAb (coordSquare R r)).map ((constantSheaf _ Ab.{u + 1}).map k) ≫
        signAct R r i M' :=
  deckAct_naturality _ _ _ k

end CoordSign

end ChowlaDraft.Pencil
