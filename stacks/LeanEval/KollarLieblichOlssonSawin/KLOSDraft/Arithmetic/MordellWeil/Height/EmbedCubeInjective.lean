module

public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism

set_option maxSynthPendingDepth 3

/-!
# Injectivity of an immersion on rational points (node `HT-3`, piece (d))
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Stacks.Ample Stacks.ProjectiveFromSections

namespace KLOS.MordellWeil.Height

universe u

/-- If the morphism `φ_{(M, t)} : X ⟶ ℙ^r_L` attached to generating sections of an invertible module
is an immersion, then it is injective on `L`-rational points (it is a monomorphism). -/
theorem injective_toProjectiveSpaceOver_points {L : Type u} [Field L]
    {X : Over (Spec (.of L))} (M : X.left.Modules) [IsInvertibleModule X.left M] {r : ℕ}
    (t : Fin (r + 1) → Γ(M, ⊤)) (ht : GeneratesStalks t)
    (h : IsImmersion (toProjectiveSpaceOver t ht X.hom)) :
    Function.Injective (fun x : (𝟙_ (Over (Spec (.of L))) ⟶ X) =>
      x.left ≫ toProjectiveSpaceOver t ht X.hom) := by
  intro x y hxy
  have : Mono (toProjectiveSpaceOver t ht X.hom) := inferInstance
  exact Over.OverMorphism.ext ((cancel_mono _).1 hxy)

/-- For `ℒ` ample on a scheme `X` locally of finite type over `L`, for all large `d` there are
generating sections of `ℒ^{⊗ d}` whose attached morphism to `ℙ^r_L` is an immersion, hence
injective on `L`-points. -/
theorem exists_injective_toProjectiveSpaceOver_points {L : Type u} [Field L]
    {X : Over (Spec (.of L))} [LocallyOfFiniteType X.hom] (M : X.left.Modules)
    [IsInvertibleModule X.left M] (hM : IsAmple X.left M) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (r : ℕ) (t : Fin (r + 1) → Γ(tensorPowModule X.left M (d : ℤ), ⊤))
        (ht : GeneratesStalks t),
        IsImmersion (toProjectiveSpaceOver t ht X.hom) ∧
        Function.Injective (fun x : (𝟙_ (Over (Spec (.of L))) ⟶ X) =>
          x.left ≫ toProjectiveSpaceOver t ht X.hom) := by
  obtain ⟨d₀, h1, hall⟩ :=
    Stacks.AmpleFibreNeighbourhood.exists_generatesStalks_isImmersion_toProjectiveSpaceOver_of_isAmple
      X.hom M hM
  refine ⟨d₀, h1, fun d hd => ?_⟩
  obtain ⟨r, t, ht, himm⟩ := hall d hd
  exact ⟨r, t, ht, himm, injective_toProjectiveSpaceOver_points _ t ht himm⟩

end KLOS.MordellWeil.Height

end
