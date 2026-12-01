module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilSpread

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: affine charts and ring maps
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)

/-- A morphism `Spec A ⟶ Y` all of whose points lie in an affine open `V` factors through
`Spec Γ(Y, V)`. -/
theorem exists_spec_lift {A : CommRingCat.{u}} (a : Spec A ⟶ Y) (ha : ∀ p, a p ∈ V) :
    ∃ ρ : Γ(Y, V) ⟶ A, a = Spec.map ρ ≫ hV.fromSpec := by
  have hr : Set.range a ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact ha p
  refine ⟨Spec.preimage (IsOpenImmersion.lift hV.fromSpec a hr), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem spec_lift_unique {A : CommRingCat.{u}} {ρ ρ' : Γ(Y, V) ⟶ A}
    (h : Spec.map ρ ≫ hV.fromSpec = Spec.map ρ' ≫ hV.fromSpec) : ρ = ρ' := by
  have := (cancel_mono hV.fromSpec).mp h
  exact Spec.map_injective this

end KLOS.AV

end
