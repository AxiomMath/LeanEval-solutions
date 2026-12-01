module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# The zero scheme of a section is invariant under isomorphisms of modules
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}}

/-- The `Γ(X,U)`-linear map induced on sections by a morphism of modules. -/
def appLinear {M N : X.Modules} (γ : M ⟶ N) (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun x := γ.app U x
  map_add' x y := by simp
  map_smul' r x := by simp

theorem appLinear_apply {M N : X.Modules} (γ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    appLinear γ U x = γ.app U x := rfl

theorem app_restrict {M N : X.Modules} (γ : M ⟶ N) {U V : X.Opens} (h : U ≤ V) (x : Γ(M, V)) :
    γ.app U (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (γ.app V x) :=
  (PresheafOfModules.naturality_apply γ.val (homOfLE h).op x)

theorem zeroSchemeOfSection_iso {M N : X.Modules} (γ : M ≅ N) (s : Γ(M, ⊤)) :
    Stacks.Chow.zeroSchemeOfSection X N (γ.hom.app ⊤ s) = Stacks.Chow.zeroSchemeOfSection X M s := by
  unfold Stacks.Chow.zeroSchemeOfSection
  congr 1
  funext U
  congr 1
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (appLinear γ.hom U.1), ?_⟩
    simp only [LinearMap.comp_apply, appLinear_apply]
    rw [app_restrict]
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (appLinear γ.inv U.1), ?_⟩
    simp only [LinearMap.comp_apply, appLinear_apply]
    rw [app_restrict]
    have h1 : γ.inv.app ⊤ (γ.hom.app ⊤ s) = s := by
      rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
      simp [Scheme.Modules.Hom.id_app]
    rw [h1]

end KLOS.FreshPair

end
