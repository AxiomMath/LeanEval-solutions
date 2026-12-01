module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV7
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV8LA

set_option maxSynthPendingDepth 3

/-!
# Base change bases transported to `X`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

section Basis

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X X₀ : Scheme.{u}}
  {f₀ : X₀ ⟶ Spec (.of k₀)} (e : Bertini.baseChange f₀ k ≅ X) (g : X ⟶ X₀)
  (heg : e.hom ≫ g = Lefschetz.bcProj f₀ k)
  (N : X₀.Modules) [IsInvertibleModule X₀ N] (L : X.Modules) [IsInvertibleModule X L]
  (ι : L ≅ (Scheme.Modules.pullback g).obj N)
  (f : X ⟶ Spec (.of k)) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)

/-- A `k₀`-basis of the sections of `N^d` gives a `k`-basis of the sections of `L^d` on `X`, whose
vectors are the images under `embₗ`. -/
theorem exists_kbasis [IsProper f₀] (d : ℕ) {ι' : Type*}
    (b₀ : Module.Basis ι' k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ N (d : ℤ)))) :
    ∃ b : Module.Basis ι' k (Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ))),
      ∀ i, b i = embₗ f₀ e g heg N L ι f he d (b₀ i) := by
  haveI : CompactSpace X₀ := ⟨by simpa using (quasiCompact_iff_forall_isAffineOpen.1
    (inferInstance : QuasiCompact f₀) ⊤ (isAffineOpen_top _))⟩
  haveI : (tensorPowModule X₀ N (d : ℤ)).IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _
  obtain ⟨bk, hbk⟩ := exists_bcBasis (k := k) f₀ (tensorPowModule X₀ N (d : ℤ)) b₀
  refine ⟨bk.map (transportEquiv f₀ e g heg N L ι f he d).symm, fun i => ?_⟩
  simp only [Module.Basis.map_apply, hbk]
  rfl

end Basis

end KLOS.Ji

end
