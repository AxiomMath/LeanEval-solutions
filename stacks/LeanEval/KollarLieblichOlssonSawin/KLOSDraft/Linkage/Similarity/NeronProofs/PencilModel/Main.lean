module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Leaves

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `exists_pencilModel` (book 8.4.7 steps (a)–(d)) from the leaves of `Leaves.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

theorem exists_pencilModel (hS : NPVar S K gS) [IsIntegral S] [IsLocallyNoetherian S]
    (hdim : topologicalKrullDim S = 2) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
    (r : ℕ) (p : Fin r → S) (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (V : S.Opens) (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    (G : Set K) (hGcof : Gᶜ.Finite)
    (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V)
    (J : Type) [Fintype J] (B : J → CodimOne S)
    (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
    (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
    (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS)) :
    Nonempty (PencilModel L s₀ s₁ gS r p V G J B hG) := by
  obtain ⟨M⟩ := exists_kModel hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B hBsub hBcomp hBirr
  obtain ⟨P⟩ := kModel_graphModel L s₀ s₁ r p V G hG J B M
  obtain ⟨Q, -⟩ := graphModel_pencilModel hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B hBsub
    hBcomp hBirr P
  exact ⟨Q⟩

end KLOS.Lsim

end
