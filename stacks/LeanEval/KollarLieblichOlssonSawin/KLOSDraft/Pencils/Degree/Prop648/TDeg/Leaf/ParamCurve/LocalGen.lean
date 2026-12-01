module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible

set_option maxSynthPendingDepth 3

/-!
# Local generators of a locally trivial module on a scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

variable {X : Scheme.{u}}

theorem exists_local_generator (M : X.Modules)
    [h : Stacks.SheafOfModules.Invertible.IsLocallyTrivial (R := X.ringCatSheaf) M] (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ e : Γ(M, W), ∀ (V : X.Opens) (hV : V ≤ W),
      Function.Bijective (fun c : Γ(X, V) => c • M.presheaf.map (homOfLE hV).op e) := by
  obtain ⟨I, Xi, hcov, he⟩ := h.exists_trivializing_cover
  rw [Opens.coversTop_iff] at hcov
  have : x ∈ ⨆ i, Xi i := by rw [hcov.iSup_eq_top]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp this
  obtain ⟨e⟩ := he i
  refine ⟨Xi i, hi, ?_⟩
  let W := Xi i
  let T : Over W := Over.mk (𝟙 W)
  let ε := e.inv.val
  let e0 := (ε.app (op T)).hom
    (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op T) from
      (1 : X.ringCatSheaf.obj.obj (op W)))
  refine ⟨e0, fun V hV => ?_⟩
  let V' : Over W := Over.mk (homOfLE hV)
  have hiso : IsIso (ε.app (op V')) := by
    have : IsIso e.inv.val := (SheafOfModules.forget _).map_isIso e.inv
    exact (PresheafOfModules.evaluation _ (op V')).map_isIso ε
  have hb := ConcreteCategory.bijective_of_isIso (ε.app (op V'))
  let g : V' ⟶ T := Over.homMk (homOfLE hV)
  have hnat := ConcreteCategory.congr_hom (ε.naturality g.op)
    (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op T) from
      (1 : X.ringCatSheaf.obj.obj (op W)))
  have key : ∀ c : Γ(X, V), (ε.app (op V')).hom
      (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from c) =
      c • M.presheaf.map (homOfLE hV).op e0 := by
    intro c
    have hnat' := hnat
    simp only [ConcreteCategory.comp_apply] at hnat'
    have h1 : (ε.app (op V')).hom
        (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
          (1 : (X.ringCatSheaf.over W).obj.obj (op V'))) =
        M.presheaf.map (homOfLE hV).op e0 := by
      have h0 : (SheafOfModules.unit (X.ringCatSheaf.over W)).val.map g.op
          (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op T) from
            (1 : X.ringCatSheaf.obj.obj (op W))) =
          (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
            (1 : (X.ringCatSheaf.over W).obj.obj (op V'))) :=
        map_one ((X.ringCatSheaf.over W).obj.map g.op).hom
      rw [← h0]
      exact hnat'
    have h3 := (ε.app (op V')).hom.map_smul (c : (X.ringCatSheaf.over W).obj.obj (op V'))
      (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
        (1 : (X.ringCatSheaf.over W).obj.obj (op V')))
    rw [h1] at h3
    have h4 : (ε.app (op V')).hom
        (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
          ((c : (X.ringCatSheaf.over W).obj.obj (op V')) * 1)) = _ := h3
    have h5 : (ε.app (op V')).hom
        (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
          ((c : (X.ringCatSheaf.over W).obj.obj (op V')) * 1)) =
        (ε.app (op V')).hom
        (show (SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V') from
          (c : (X.ringCatSheaf.over W).obj.obj (op V'))) :=
      congrArg _ (mul_one (c : (X.ringCatSheaf.over W).obj.obj (op V')))
    exact h5.symm.trans h4
  have hfun : (fun c : Γ(X, V) => c • M.presheaf.map (homOfLE hV).op e0) =
      ⇑(ConcreteCategory.hom (ε.app (op V'))) := funext fun c => (key c).symm
  rw [hfun]
  exact hb

end KLOS.Pencil.ParamCurve

end
