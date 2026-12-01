module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.KModel

set_option maxSynthPendingDepth 3

/-!
# The hypotheses of `exists_kModel`, bundled  (see `LeafA.lean`)

`PencilHyp` collects the hypotheses of the (corrected) statement of `exists_kModel`, so that the
sub-lemmas in `Spread*.lean` can take a single hypothesis.  Note that `hG` (the members over
`u ∈ G` are integral, smooth over `K` and contained in the regular locus `V`) is part of it: without
it `exists_kModel` is false (pencil of cubics with a common node).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

/-- The hypotheses of `exists_kModel` (with the missing `hG`). -/
structure PencilHyp {S : Scheme.{u}} {K : Type u} [Field K] (gS : S ⟶ Spec (.of K))
    (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (s₀ s₁ : Γ(L, ⊤)) (r : ℕ) (p : Fin r → S) (V : S.Opens) (G : Set K)
    (J : Type) [Fintype J] (B : J → CodimOne S) : Prop where
  hS : NPVar S K gS
  isIntegral : IsIntegral S
  isLocallyNoetherian : IsLocallyNoetherian S
  hdim : topologicalKrullDim S = 2
  hp : Function.Injective p
  hpc : ∀ i, IsClosed ({p i} : Set S)
  hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p
  hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)}
  hGcof : Gᶜ.Finite
  hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V
  hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g
  hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y
  hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS)

end KLOS.Lsim

end
