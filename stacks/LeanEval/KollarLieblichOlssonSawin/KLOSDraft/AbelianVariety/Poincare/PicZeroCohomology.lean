module

public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.PullbackHgroupComposition

set_option maxSynthPendingDepth 3

/-!
# Cohomology lemmas for the `Pic⁰` vanishing theorem (C-c.1)

Transport of `cohomologyK` along isomorphisms of modules and the vanishing consequence of the
Künneth formula.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite

universe u

namespace KLOS.AV.PicZero

open Stacks.CechKunneth RingedSpaceModuleAdjunction Stacks.DeRham.GysinCohomologyBaseChange

variable {k : Type u} [Field k]

/-- `cohomologyK` is invariant under isomorphisms of modules. -/
theorem subsingleton_cohomologyK_of_iso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {F F' : X.Modules}
    (e : F ≅ F') (n : ℕ) [Subsingleton (cohomologyK f F' n)] : Subsingleton (cohomologyK f F n) :=
  (((ModuleCat.restrictScalars (structureRingHom f)).mapIso
    (((_root_.SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).rightDerived n).mapIso
      e)).toLinearEquiv).toEquiv.subsingleton

/-- Künneth vanishing: if in every bidegree `(p, q)` with `p + q = n` one of the factors has no
cohomology, then the external tensor product has none in degree `n`. -/
theorem subsingleton_cohomologyK_externalTensorProduct {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (g : Y ⟶ Spec (.of k)) [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] (F : X.Modules) (G : Y.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] [CompactSpace X] [CompactSpace Y] (n : ℕ)
    (h : ∀ p q : ℕ, p + q = n →
      Subsingleton (cohomologyK f F p) ∨ Subsingleton (cohomologyK g G q)) :
    Subsingleton (cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) n) := by
  refine (kunnethIsoOfAffineDiagonal k f g F G n).toEquiv.subsingleton_congr.mpr ?_
  refine ⟨fun a b => ?_⟩
  ext ⟨⟨p, q⟩, hpq⟩
  rcases h p q hpq with h1 | h2
  · exact Subsingleton.elim (α := TensorProduct k _ _) _ _
  · exact Subsingleton.elim (α := TensorProduct k _ _) _ _


/-- The cohomology of `cohomologyK` is that of the abelian-group valued `Hgroup`. -/
theorem subsingleton_cohomologyK_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (M : X.Modules) (n : ℕ) :
    Subsingleton (cohomologyK f M n) ↔
      Subsingleton (Hgroup (structureSheafRing X.toRingedSpace) ⊤ n M) := by
  let e2 := (Functor.rightDerivedCompIso (moduleGlobalSections X)
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat) n).app M
  let e3 : ((moduleGlobalSections X ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat).rightDerived n).obj M
     ≃+ (((moduleGlobalSections X).rightDerived n).obj M) := e2.addCommGroupIsoToAddEquiv
  have h : Subsingleton (cohomologyK f M n) ↔ Subsingleton (((moduleGlobalSections X ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat).rightDerived n).obj M) :=
    e3.toEquiv.subsingleton_congr.symm
  exact h

/-- `H⁰(X, F)` is the module of global sections. -/
theorem subsingleton_cohomologyK_zero_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    Subsingleton (cohomologyK f F 0) ↔ Subsingleton Γ(F, ⊤) := by
  have e := (Functor.rightDerivedZeroIsoSelf (moduleGlobalSections X)).app F
  let e' := (ModuleCat.restrictScalars (structureRingHom f)).mapIso e
  have h : Subsingleton (cohomologyK f F 0) ↔
      Subsingleton ((ModuleCat.restrictScalars (structureRingHom f)).obj
        ((moduleGlobalSections X).obj F)) :=
    e'.toLinearEquiv.toEquiv.subsingleton_congr
  exact h

section Retraction

variable {X W : Scheme.{u}} (i : X ⟶ W) (π : W ⟶ X)

theorem isIso_aux {C : Type*} [Category C] {A B B' D E F : C} (a : A ⟶ B) (b : B ⟶ B')
    (c : B' ≅ D) (d : D ≅ E) (e : E ≅ F) (h : IsIso (a ≫ b)) :
    IsIso (a ≫ b ≫ c.hom ≫ d.hom ≫ e.hom) := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  infer_instance

/-- The unit of `π^*`. -/
abbrev unitπ (M : X.Modules) : M ⟶ (modulePushforward π.toLRSHom.toShHom).obj
    ((Scheme.Modules.pullback π).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M

abbrev uniti (M : W.Modules) : M ⟶ (modulePushforward i.toLRSHom.toShHom).obj
    ((Scheme.Modules.pullback i).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M

/-- The composite of the two units, read as a map into `M'' = i^*π^*M` over the identity. -/
def retractionMap (hG : i.toLRSHom.toShHom ≫ π.toLRSHom.toShHom = 𝟙 X.toRingedSpace)
    (M : X.Modules) : M ⟶ (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback π).obj M) :=
  unitπ π M ≫ (modulePushforward π.toLRSHom.toShHom).map (uniti i _) ≫
    (modulePushforwardComp i.toLRSHom.toShHom π.toLRSHom.toShHom).hom.app _ ≫
    eqToHom (congrArg (fun g => (modulePushforward g).obj
      ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback π).obj M))) hG) ≫
    (modulePushforwardId X.toRingedSpace).hom.app _

theorem isIso_retractionMap (hG : i.toLRSHom.toShHom ≫ π.toLRSHom.toShHom = 𝟙 X.toRingedSpace)
    (hi : i ≫ π = 𝟙 X) (M : X.Modules) : IsIso (retractionMap i π hG M) := by
  unfold retractionMap
  have : (Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward π).IsEquivalence := by
    refine Functor.isEquivalence_of_iso (F := 𝟭 X.Modules) ?_
    exact ((Scheme.Modules.pushforwardId X).symm ≪≫ Scheme.Modules.pushforwardCongr hi.symm ≪≫
      Scheme.Modules.pushforwardComp i π)
  have hu : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction π).comp
    (Scheme.Modules.pullbackPushforwardAdjunction i)).unit.app M) := inferInstance
  exact isIso_aux _ _ ((modulePushforwardComp i.toLRSHom.toShHom π.toLRSHom.toShHom).app _) (eqToIso (congrArg (fun g => (modulePushforward g).obj
      ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback π).obj M))) hG)) ((modulePushforwardId X.toRingedSpace).app _) hu

theorem pullbackHgroup_retraction (hG : i.toLRSHom.toShHom ≫ π.toLRSHom.toShHom = 𝟙 X.toRingedSpace)
    (M : X.Modules) (n : ℕ) :
    pullbackHgroup (CohomologyPullbackComparison.canonical π.toLRSHom.toShHom) 0 (n : ℤ) n
        (by simp) (unitπ π M) ≫
      pullbackHgroup (CohomologyPullbackComparison.canonical i.toLRSHom.toShHom) 0 (n : ℤ) n
        (by simp) (uniti i _) =
    (Hfunctor (structureSheafRing X.toRingedSpace) ⊤ n).map (retractionMap i π hG M) := by
  exact (pullbackHgroup_canonical_comp i.toLRSHom.toShHom π.toLRSHom.toShHom 0 (n : ℤ) n (by simp)
    (unitπ π M) (uniti i _)).symm.trans (pullbackHgroup_canonical_of_eq_id hG 0 (n : ℤ) n (by simp) _)

theorem subsingleton_Hgroup_of_retraction (hi : i ≫ π = 𝟙 X) (M : X.Modules) (n : ℕ)
    [Subsingleton (Hgroup (structureSheafRing W.toRingedSpace) ⊤ n
      ((Scheme.Modules.pullback π).obj M))] :
    Subsingleton (Hgroup (structureSheafRing X.toRingedSpace) ⊤ n M) := by
  have hG : i.toLRSHom.toShHom ≫ π.toLRSHom.toShHom = 𝟙 X.toRingedSpace := by
    calc i.toLRSHom.toShHom ≫ π.toLRSHom.toShHom = (i ≫ π).toLRSHom.toShHom := rfl
      _ = _ := by rw [hi]; rfl
  have h1 := pullbackHgroup_retraction i π hG M n
  haveI h2 : IsIso (retractionMap i π hG M) := isIso_retractionMap i π hG hi M
  haveI : IsIso ((Hfunctor (structureSheafRing X.toRingedSpace) ⊤ n).map
      (retractionMap i π hG M)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ h2
  have hinj := (asIso ((Hfunctor (structureSheafRing X.toRingedSpace) ⊤ n).map
      (retractionMap i π hG M))).addCommGroupIsoToAddEquiv.injective
  refine ⟨fun x y => hinj ?_⟩
  have hxy := Subsingleton.elim
    ((pullbackHgroup (CohomologyPullbackComparison.canonical π.toLRSHom.toShHom) 0 (n : ℤ) n
        (by simp) (unitπ π M)).hom x)
    ((pullbackHgroup (CohomologyPullbackComparison.canonical π.toLRSHom.toShHom) 0 (n : ℤ) n
        (by simp) (unitπ π M)).hom y)
  have := congrArg (fun g => g.hom x) h1
  have h3 := congrArg (fun g => g.hom y) h1
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hxy] at this h3
  exact this.symm.trans h3


/-- **Retraction.** If `i ≫ π = 𝟙 X`, then `Hⁿ(X, F)` injects into `Hⁿ(W, π^*F)`; in particular,
vanishing of the latter forces vanishing of the former. -/
theorem subsingleton_cohomologyK_of_retraction (f : X ⟶ Spec (.of k)) (hi : i ≫ π = 𝟙 X)
    (F : X.Modules) (n : ℕ)
    [Subsingleton (cohomologyK (π ≫ f) ((Scheme.Modules.pullback π).obj F) n)] :
    Subsingleton (cohomologyK f F n) := by
  rw [subsingleton_cohomologyK_iff] at *
  exact subsingleton_Hgroup_of_retraction i π hi F n

end Retraction

end KLOS.AV.PicZero

end
