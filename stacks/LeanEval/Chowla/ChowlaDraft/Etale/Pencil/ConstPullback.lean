module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstantCoefficientsCohomologyUnconditional

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000


/-!
# Inverse image of constant abelian sheaves, and its unit

For an adjunction `F ⊣ g_*` of abelian sheaves on the small étale sites, `F (const M) ≅ const M`
(both are left adjoint to sections over the base change of the final object), and the unit
`const M ⟶ g_* F (const M) ≅ g_* const M` is the canonical map `deckTheta g M`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

section ConstIso

variable {A B : Scheme.{u}} (g : A ⟶ B)
  {F : Sheaf B.smallEtaleTopology Ab.{u + 1} ⥤ Sheaf A.smallEtaleTopology Ab.{u + 1}}
  (adj : F ⊣ smallEtalePushforwardAb g)

/-- Any inverse image functor `F ⊣ g_*` carries `const M` to `const M`. -/
def constPullbackIso (M : AddCommGrpCat.{u + 1}) : F.obj (constAb B M) ≅ constAb A M :=
  (((constantSheafAdj B.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId B)).comp
    adj).leftAdjointUniq
    (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
      ((isTerminalEtaleMkId B).isTerminalObj (smallEtaleBaseChange g)))).app M

/-- The unit of `F ⊣ g_*` at `const M`, followed by `g_*` of the comparison, is `deckTheta`. -/
theorem unit_constPullbackIso (M : AddCommGrpCat.{u + 1}) :
    adj.unit.app (constAb B M) ≫ (smallEtalePushforwardAb g).map (constPullbackIso g adj M).hom =
      deckTheta g M := by
  unfold deckTheta
  rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj B.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId B)).comp adj)
    (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
      ((isTerminalEtaleMkId B).isTerminalObj (smallEtaleBaseChange g))) M
  rw [Adjunction.comp_unit_app] at h
  have hE : (constantSheafAdj A.smallEtaleTopology Ab.{u + 1}
      ((isTerminalEtaleMkId B).isTerminalObj (smallEtaleBaseChange g))).unit.app M =
      deckEps g M := by
    unfold deckEps
    rw [constantSheafAdj_unit_eq, constantSheafAdj_unit_eq]
    have := (toSheafify A.smallEtaleTopology ((Functor.const _).obj M)).naturality
      (op ((isTerminalEtaleMkId A).from ((smallEtaleBaseChange g).obj (Scheme.Etale.mk (𝟙 B)))))
    simp only [Functor.const_obj_map, Category.id_comp] at this
    erw [Category.id_comp] at this
    exact this
  rw [← hE, ← h, Functor.map_comp, Category.assoc]
  rfl

end ConstIso

section PushConst

variable {A B S : Scheme.{u}}

/-- For `q : A ⟶ B`, `ρ : B ⟶ S` and `π = q ≫ ρ`, the map `ρ_* const M ⟶ π_* const M` induced
by the canonical map `const M ⟶ q_* const M`. -/
def pushConst (q : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S) (h : π = q ≫ ρ) (M : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb ρ).obj (constAb B M) ⟶ (smallEtalePushforwardAb π).obj (constAb A M) :=
  (smallEtalePushforwardAb ρ).map (deckTheta q M) ≫
    (smallEtalePushforwardAbComp' q ρ π h).hom.app (constAb A M)

/-- `deckTheta ρ ≫ pushConst q = deckTheta π`. -/
theorem deckTheta_comp_pushConst (q : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S) (h : π = q ≫ ρ)
    (M : AddCommGrpCat.{u + 1}) :
    deckTheta ρ M ≫ pushConst q ρ π h M = deckTheta π M :=
  (deckTheta_comp q ρ π h M).symm

/-- The difference of `pushConst` along two lifts `q`, `q'` of `π` through `ρ`. -/
def pushConstSub (q q' : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S) (h : π = q ≫ ρ) (h' : π = q' ≫ ρ)
    (M : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb ρ).obj (constAb B M) ⟶ (smallEtalePushforwardAb π).obj (constAb A M) :=
  pushConst q ρ π h M - pushConst q' ρ π h' M

/-- Two lifts `q`, `q'` of `π` through `ρ` give the same map on the unit. -/
theorem deckTheta_comp_pushConstSub (q q' : A ⟶ B) (ρ : B ⟶ S) (π : A ⟶ S) (h : π = q ≫ ρ)
    (h' : π = q' ≫ ρ) (M : AddCommGrpCat.{u + 1}) :
    deckTheta ρ M ≫ pushConstSub q q' ρ π h h' M = 0 := by
  rw [pushConstSub, Preadditive.comp_sub, deckTheta_comp_pushConst, deckTheta_comp_pushConst,
    sub_self]

end PushConst

theorem comp_comp_of_comp_eq_id {C : Type*} [Category* C] {a b d : C} (A : a ⟶ b) (B : b ⟶ a)
    (f : a ⟶ d) (h : A ≫ B = 𝟙 _) : A ≫ B ≫ f = f := by
  rw [← Category.assoc, h, Category.id_comp]

section ModuleSide

variable (N : ℕ) {Y T : Scheme.{u}} (g : Y ⟶ T)

/-- The coefficient group `ULift (ZMod N)` as an abelian group. -/
abbrev zmodAb : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} (ZMod N))

/-- The underlying abelian sheaf of the constant sheaf of `ZMod N`-modules is the constant
abelian sheaf. -/
def forgetConstIso (X : Scheme.{u}) :
    (etaleModuleForgetAb (ZMod N) X).obj (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N X) ≅
      constAb X (zmodAb N) :=
  (etaleModuleForgetConstantSheafIsoGeneral (ZMod N) X).app
    (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)))

/-- The underlying abelian sheaf of `g⁻¹ Λ` (module inverse image of the constant sheaf) is the
constant abelian sheaf on `Y`. -/
def forgetInvImageIso :
    (etaleModuleForgetAb (ZMod N) Y).obj ((etaleModuleInverseImage (ZMod N) g).obj
      (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T)) ≅ constAb Y (zmodAb N) :=
  ((etaleModuleUnderlyingAbelianInverseImageIso (ZMod N) g).symm.app
      (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T)) ≪≫
    (etaleAbelianInverseImage.{u, 0} g).mapIso (forgetConstIso N T) ≪≫
    constPullbackIso g (etaleAbelianInverseImageDirectImageAdj.{u, 0} g) (zmodAb N)

/-- Forgetting the module structure, the unit `Λ ⟶ g_* g⁻¹ Λ` is `deckTheta`. -/
theorem forget_unit_forgetInvImageIso :
    (etaleModuleForgetAb (ZMod N) T).map
        ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) g).unit.app
          (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T)) ≫
      (smallEtalePushforwardAb g).map (forgetInvImageIso N g).hom =
    (forgetConstIso N T).hom ≫ deckTheta g (zmodAb N) := by
  have h1 := etaleModuleUnderlyingAbelianInverseImageIso_unit' (ZMod N) g
    (ChowlaAndTwinPrimeOverFqT.constSheafN.{u} N T)
  have h2 := (etaleAbelianInverseImageDirectImageAdj.{u, 0} g).unit.naturality
    (forgetConstIso N T).hom
  have h3 := unit_constPullbackIso g (etaleAbelianInverseImageDirectImageAdj.{u, 0} g) (zmodAb N)
  erw [h1]
  have key : ((smallEtaleBaseChange g).sheafPushforwardContinuous AddCommGrpCat T.smallEtaleTopology
        Y.smallEtaleTopology).map ((etaleModuleUnderlyingAbelianInverseImageIso (ZMod N) g).hom.app
          (ChowlaAndTwinPrimeOverFqT.constSheafN N T)) ≫
      (smallEtalePushforwardAb g).map ((etaleModuleUnderlyingAbelianInverseImageIso (ZMod N) g).symm.app
          (ChowlaAndTwinPrimeOverFqT.constSheafN N T)).hom = 𝟙 _ := by
    erw [← Functor.map_comp]
    simp
    rfl
  simp only [forgetInvImageIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  erw [Category.assoc, comp_comp_of_comp_eq_id _ _ _ key, ← Category.assoc]
  erw [← h2]
  erw [Category.assoc]
  erw [h3]
  rfl

end ModuleSide

end ChowlaDraft.Pencil
