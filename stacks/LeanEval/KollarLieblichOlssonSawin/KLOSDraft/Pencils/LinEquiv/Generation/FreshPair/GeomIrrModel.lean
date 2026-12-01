module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrrBundle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Projective model of an immersed geometrically irreducible variety

Assembly of `exists_image_model` (piece 1, proved) and `exists_hyperplane_bundle` (piece 2).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.FreshPair

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

/-- **Projective model of an immersed variety** (closure of `ν(Z)` in `ℙᴺ`, with the hyperplane
bundle and the coordinate linear system). -/
theorem exists_projective_model (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyIrreducible f]
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L] (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    [IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper g)
      (_ : GeometricallyIrreducible g)
      (M : Y.Modules) (_ : IsInvertibleModule Y M) (VY : LinSys g M)
      (_ : FiniteDimensional k VY) (ρ : (Fin (N + 1) → k) →ₗ[k] VY) (φ : Z ⟶ Y),
      IsOpenImmersion φ ∧ φ ≫ g = f ∧ Scheme.Modules.IsAmple Y M ∧ IsBaseFree VY ∧
      Function.Surjective ρ ∧
      ∀ ℓ, φ ⁻¹' locus (ρ ℓ) = (zeroScheme Z L (KLOS.hyperplaneSection f s ℓ)).support := by
  classical
  obtain ⟨Y, g, hY, hYp, hgeom, φ, ι, hφ, hφg, hι, hφι, hιg⟩ := exists_image_model f s hs
  obtain ⟨M, hM, t, hamp, hbf, hloc⟩ := exists_hyperplane_bundle f s hs g φ ι hφg hφι hιg
  let ρ0 : (Fin (N + 1) → k) →ₗ[k] Stacks.Bertini.globalSections k g M :=
    Fintype.linearCombination k (fun i => (t i : Stacks.Bertini.globalSections k g M))
  have hsec : ∀ ℓ, (ρ0 ℓ : Γ(M, ⊤)) = KLOS.hyperplaneSection g t ℓ := fun ℓ => by
    simp only [ρ0, Fintype.linearCombination_apply, KLOS.hyperplaneSection]
    rfl
  let VY : LinSys g M := LinearMap.range ρ0
  haveI : FiniteDimensional k VY := inferInstance
  refine ⟨Y, g, hY, hYp, hgeom, M, hM, VY, this, ρ0.rangeRestrict, φ, hφ, hφg, hamp, ?_,
    LinearMap.surjective_rangeRestrict ρ0, ?_⟩
  · intro y
    obtain ⟨ℓ, hℓ⟩ := hbf y
    exact ⟨ρ0 ℓ, ⟨ℓ, rfl⟩, by rw [show (ρ0 ℓ : Γ(M, ⊤)) = _ from hsec ℓ]; exact hℓ⟩
  · intro ℓ
    rw [← hloc ℓ]
    show φ ⁻¹' zeroLocus M (ρ0 ℓ : Γ(M, ⊤)) = _
    rw [hsec ℓ]

end KLOS.FreshPair

end
