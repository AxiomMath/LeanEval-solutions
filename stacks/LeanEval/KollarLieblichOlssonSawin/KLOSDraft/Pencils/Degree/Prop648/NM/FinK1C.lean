module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1B

set_option maxSynthPendingDepth 3

/-!
# Transfer of surjectivity of the unit along isomorphisms
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Stacks.Ample Opposite

universe u

namespace KLOS.P648.NM

theorem pullbackGlobalSections_eq_unit_app' {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules)
    (s : Γ(F, ⊤)) :
    pullbackGlobalSections g F s =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s := by
  show ((Scheme.Modules.pullback g).obj F).presheaf.map (𝟙 (op (⊤ : X.Opens)))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (⊤ : Y.Opens) s) = _
  exact Functor.map_id_apply _ _ _

theorem surjective_pullbackGlobalSections_of_iso {Z X : Scheme.{u}} (i : Z ⟶ X)
    {A B : X.Modules} (τ : A ≅ B)
    (h : Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A).app ⊤)) :
    Function.Surjective (pullbackGlobalSections i B) := by
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction i).unit_naturality τ.hom
  set Ψ := (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map τ.hom) with hΨ
  haveI : IsIso Ψ := inferInstance
  have key : ∀ x : Γ(A, ⊤),
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B).app ⊤ (τ.hom.app ⊤ x) =
      Ψ.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A).app ⊤ x) := by
    intro x
    have := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ x) hnat
    exact this.symm
  have hΨinv : ∀ y, Ψ.app ⊤ ((inv Ψ).app ⊤ y) = y := by
    intro y
    have := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ y) (IsIso.inv_hom_id Ψ)
    exact this
  intro y
  let y' : ↑Γ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B), ⊤) := y
  obtain ⟨x, hx⟩ := h ((inv Ψ).app ⊤ y')
  refine ⟨τ.hom.app ⊤ x, ?_⟩
  rw [pullbackGlobalSections_eq_unit_app', key, hx]
  exact hΨinv y'

end KLOS.P648.NM

end
