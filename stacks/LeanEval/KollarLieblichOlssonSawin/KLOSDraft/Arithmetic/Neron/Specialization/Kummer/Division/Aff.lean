module
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Morphisms from affine schemes to `Spec R`

An affine scheme over `Spec R` is isomorphic over `Spec R` to `Spec C` for an `R`-algebra `C`.

## Main results
* `KLOS.Neron.Spec.Division.exists_iso_spec` : any morphism `W ⟶ Spec R` from an affine `W` is,
  up to isomorphism of `W` with some `Spec C`, `Spec` of a ring map `R ⟶ C`.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace KLOS.Neron.Spec.Division

/-- A morphism from an affine scheme to `Spec R` is `Spec` of a ring map up to iso. -/
theorem exists_iso_spec {W : Scheme.{u}} [IsAffine W] {R : CommRingCat.{u}} (p : W ⟶ Spec R) :
    ∃ (C : CommRingCat.{u}) (φ : R ⟶ C) (e : W ≅ Spec C), e.hom ≫ Spec.map φ = p := by
  refine ⟨Γ(W, ⊤), (Scheme.ΓSpecIso R).inv ≫ p.appTop, W.isoSpec, ?_⟩
  rw [Spec.map_comp]
  simp only [Scheme.isoSpec_hom]
  rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

end KLOS.Neron.Spec.Division
end
