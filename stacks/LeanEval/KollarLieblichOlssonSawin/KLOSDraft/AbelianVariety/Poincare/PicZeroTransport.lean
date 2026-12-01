module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback
public import StacksFrontier.AlgebraicGeometry.ModulePullbackPseudofunctor.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula

set_option maxSynthPendingDepth 3

/-!
# C-c.1: nonzero global sections pull back along an isomorphism of schemes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace KLOS.AV.PicZero

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]

/-- Pushforward of modules along an isomorphism of schemes is an equivalence. -/
instance isEquivalence_pushforward : (Scheme.Modules.pushforward f).IsEquivalence :=
  Functor.IsEquivalence.mk' (Scheme.Modules.pushforward (inv f))
    ((Scheme.Modules.pushforwardId X).symm ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id f).symm ≪≫
      (Scheme.Modules.pushforwardComp f (inv f)).symm)
    (Scheme.Modules.pushforwardComp (inv f) f ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id f) ≪≫
      Scheme.Modules.pushforwardId Y)

instance isEquivalence_pullback : (Scheme.Modules.pullback f).IsEquivalence :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isEquivalence_left_of_isEquivalence_right


instance faithful_pullback : (Scheme.Modules.pullback f).Faithful := inferInstance

/-- Every element over the top open is the value of a global section. -/
theorem exists_section_eval_top {Z : Scheme.{u}}
    (M : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    (x : M.val.obj (op (⊤ : Opens Z.toRingedSpace.carrier))) :
    ∃ s : M.sections, s.eval (op (⊤ : Opens Z.toRingedSpace.carrier)) = x := by
  refine ⟨PresheafOfModules.sectionsMk (fun U => M.val.map (homOfLE (le_top (a := U.unop))).op x)
    ?_, ?_⟩
  · intro U V g
    exact (PresheafOfModules.map_comp_apply M.val (homOfLE (le_top (a := U.unop))).op g x).symm
  · show M.val.map (homOfLE (le_top (a := (⊤ : Opens Z.toRingedSpace.carrier)))).op x = x
    have : (homOfLE (le_top (a := (⊤ : Opens Z.toRingedSpace.carrier)))).op = 𝟙 _ := rfl
    rw [this, M.val.map_id]
    rfl

/-- A section of a sheaf of modules on a scheme whose value over the top open vanishes is zero. -/
theorem eq_zero_of_eval_top {Z : Scheme.{u}}
    {M : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)} (t : M.sections)
    (h : t.eval (op (⊤ : Opens Z.toRingedSpace.carrier)) = 0) :
    M.unitHomEquiv.symm t = 0 := by
  apply M.unitHomEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine PresheafOfModules.sections_ext _ _ fun U => ?_
  have h1 : M.val.map (homOfLE (le_top (a := U.unop))).op (t.eval (op ⊤)) = t.eval U :=
    PresheafOfModules.sections_property t (homOfLE (le_top (a := U.unop))).op
  show t.eval U = (M.unitHomEquiv 0).eval U
  rw [← h1, h, map_zero]
  exact ((SheafOfModules.unitHomEquiv_apply_coe M 0 U).trans (by rfl)).symm

theorem exists_ne_zero_eval_modulePullback
    (F : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) (s : F.sections)
    (hs : s.eval (op (⊤ : Opens Y.toRingedSpace.carrier)) ≠ 0) :
    ∃ t : ((modulePullback f.toLRSHom.toShHom).obj F).sections,
      t.eval (op (⊤ : Opens X.toRingedSpace.carrier)) ≠ 0 := by
  have hF : (modulePullback f.toLRSHom.toShHom).Faithful := faithful_pullback f
  have hA : (modulePullback f.toLRSHom.toShHom).Additive :=
    inferInstanceAs ((Scheme.Modules.pullback f).Additive)
  set φ := F.unitHomEquiv.symm s with hφdef
  have hφ : φ ≠ 0 := by
    intro h
    apply hs
    have h2 : s = F.unitHomEquiv 0 := by rw [← h, hφdef, Equiv.apply_symm_apply]
    rw [h2]
    exact (SheafOfModules.unitHomEquiv_apply_coe F 0 (op ⊤)).trans (by rfl)
  have hmap : (modulePullback f.toLRSHom.toShHom).map φ ≠ 0 := by
    intro h
    exact hφ (hF.map_injective (h.trans (Functor.map_zero _ _ _).symm))
  set ψ := (modulePullbackObjUnitIso f.toLRSHom.toShHom).inv ≫
    (modulePullback f.toLRSHom.toShHom).map φ with hψdef
  have hψ : ψ ≠ 0 := by
    intro h
    apply hmap
    have := congrArg (fun g => (modulePullbackObjUnitIso f.toLRSHom.toShHom).hom ≫ g) h
    simpa [hψdef] using this
  refine ⟨((modulePullback f.toLRSHom.toShHom).obj F).unitHomEquiv ψ, fun h => hψ ?_⟩
  have := eq_zero_of_eval_top _ h
  simpa using this

end KLOS.AV.PicZero

end
