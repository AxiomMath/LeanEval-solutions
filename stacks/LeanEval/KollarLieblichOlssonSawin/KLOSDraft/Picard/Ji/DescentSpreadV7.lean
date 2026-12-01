module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB4

set_option maxSynthPendingDepth 3

/-!
# The identification `eL` induced by `g` and `ι`, and the transport identity
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

section Transport

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X X₀ : Scheme.{u}}
  (f₀ : X₀ ⟶ Spec (.of k₀)) (e : Bertini.baseChange f₀ k ≅ X) (g : X ⟶ X₀)
  (heg : e.hom ≫ g = Lefschetz.bcProj f₀ k)
  (N : X₀.Modules) [IsInvertibleModule X₀ N] (L : X.Modules) [IsInvertibleModule X L]
  (ι : L ≅ (Scheme.Modules.pullback g).obj N)

/-- The identification `e^*(L^d) ≅ (N^d)_k` induced by `ι`. -/
def eLX (d : ℕ) : (Scheme.Modules.pullback e.hom).obj (tensorPowModule X L (d : ℤ)) ≅
    Lefschetz.bcModule f₀ k (tensorPowModule X₀ N (d : ℤ)) :=
  (Scheme.Modules.pullback e.hom).mapIso (dIso g N L ι d) ≪≫
    (Scheme.Modules.pullbackComp e.hom g).app (tensorPowModule X₀ N (d : ℤ)) ≪≫
    (Scheme.Modules.pullbackCongr heg).app (tensorPowModule X₀ N (d : ℤ))

/-- **Transport identity**: `eL` carries the pullback of `embX x` to the base change of `x`. -/
theorem eLX_embX (d : ℕ) (x : Γ(tensorPowModule X₀ N (d : ℤ), ⊤)) :
    Scheme.Modules.Hom.app (eLX f₀ e g heg N L ι d).hom ⊤
      (pullbackGlobalSections e.hom _ (embX g N L ι d x)) =
    pullbackGlobalSections (Lefschetz.bcProj f₀ k) _ x := by
  have h1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback e.hom).map (dIso g N L ι d).hom) ⊤
      (pullbackGlobalSections e.hom _ (embX g N L ι d x)) =
      pullbackGlobalSections e.hom _ (pullbackGlobalSections g _ x) := by
    rw [← Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality]
    congr 1
    exact Scheme.Modules.app_inv_app (dIso g N L ι d).symm ⊤ _
  show Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr heg).app _).hom ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp e.hom g).app _).hom ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback e.hom).map (dIso g N L ι d).hom) ⊤
        (pullbackGlobalSections e.hom _ (embX g N L ι d x)))) = _
  rw [h1]
  have h2 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp e.hom g
    (tensorPowModule X₀ N (d : ℤ)) x
  rw [show ((Scheme.Modules.pullbackComp e.hom g).app (tensorPowModule X₀ N (d : ℤ))).hom =
    (Scheme.Modules.pullbackComp e.hom g).hom.app _ from rfl, h2]
  exact Stacks.Chow.FreeTower.pullbackGlobalSections_congr heg _ x

variable (f : X ⟶ Spec (.of k)) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)

/-- The bijective `k`-linear transport `Γ(X, L^d) ≃ Γ(X₀,k, (N^d)_k)`. -/
def transportEquiv (d : ℕ) : Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)) ≃ₗ[k]
    Stacks.Bertini.globalSections k (Lefschetz.bcStruct f₀ k)
      (Lefschetz.bcModule f₀ k (tensorPowModule X₀ N (d : ℤ))) :=
  LinearEquiv.ofBijective (transportₗ f₀ (tensorPowModule X₀ N (d : ℤ)) f
    (tensorPowModule X L (d : ℤ)) e he (eLX f₀ e g heg N L ι d))
    (bijective_transportₗ f₀ (tensorPowModule X₀ N (d : ℤ)) f
    (tensorPowModule X L (d : ℤ)) e he (eLX f₀ e g heg N L ι d))

/-- The semilinear map `Γ(X₀, N^d) → Γ(X, L^d)` induced by `g` and `ι`. -/
def embₗ (d : ℕ) : Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ N (d : ℤ)) →ₛₗ[algebraMap k₀ k]
    Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)) :=
  (transportEquiv f₀ e g heg N L ι f he d).symm.toLinearMap ∘ₛₗ
    bcSecₗ f₀ (tensorPowModule X₀ N (d : ℤ))

theorem embₗ_apply (d : ℕ) (x : Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ N (d : ℤ))) :
    (embₗ f₀ e g heg N L ι f he d x : Γ(tensorPowModule X L (d : ℤ), ⊤)) =
      embX g N L ι d (x : Γ(tensorPowModule X₀ N (d : ℤ), ⊤)) := by
  have h := eLX_embX f₀ e g heg N L ι d x
  have : (transportEquiv f₀ e g heg N L ι f he d).symm (bcSecₗ f₀ _ x) =
      (show Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)) from
        embX g N L ι d (show Γ(tensorPowModule X₀ N (d : ℤ), ⊤) from x)) := by
    rw [LinearEquiv.symm_apply_eq]
    exact h.symm
  exact congrArg (fun z : Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)) =>
    (z : Γ(tensorPowModule X L (d : ℤ), ⊤))) this

end Transport

end KLOS.Ji

end
