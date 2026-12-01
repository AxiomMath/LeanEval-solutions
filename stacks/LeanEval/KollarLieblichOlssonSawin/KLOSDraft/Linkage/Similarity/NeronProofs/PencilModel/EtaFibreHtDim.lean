module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.AffineLine
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# `EtaFibreHtDim`: `W` has dimension two and the height formula
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- `W ⟶ Spec K` is smooth of relative dimension two. -/
theorem GraphModel.smooth_W_two (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    SmoothOfRelativeDimension 2 (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := by
  haveI := P.smooth_W
  haveI : SmoothOfRelativeDimension 1 (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) :=
    inferInstance
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 1) _)

theorem GraphModel.topologicalKrullDim_W (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IrreducibleSpace (graphOver L s₀ s₁ gS P.Uo)] [Nonempty (graphOver L s₀ s₁ gS P.Uo)] :
    topologicalKrullDim (graphOver L s₀ s₁ gS P.Uo) = 2 := by
  haveI := P.smooth_W_two
  obtain ⟨x⟩ := ‹Nonempty (graphOver L s₀ s₁ gS P.Uo)›
  have h := topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 2
    (graphOverToLine L s₀ s₁ gS P.Uo ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) x
  have hl : LocallyOfFiniteType (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := by
    have := SmoothOfRelativeDimension.smooth 2 (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)))
    infer_instance
  have h2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K
    (graphOver L s₀ s₁ gS P.Uo) (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) x
  rw [h2, h]; rfl

end

end KLOS.Lsim

end
