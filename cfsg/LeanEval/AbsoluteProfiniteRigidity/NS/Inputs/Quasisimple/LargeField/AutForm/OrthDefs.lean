module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinates
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataQuotient

/-!
# Standard classes for `PΩ_n(q)` (node `lf-autform`)

Carrier: `matrixProjectiveDerived Q` (= `Ω(Q)/Z`, `Q` = `coordinateQuadOdd/Plus/Minus`).

Corpus: for odd/minus and for plus with `n ≥ 5` every automorphism is
`matrixProjectiveConjugation Q g`
for a semilinear similarity `g` (`matrixProjectiveImage Q = ⊤`, via
`orthogonal_geometry_model_stabilizer_preserving_image` +
`..._plus_point_family_orbit`/`tail ..._point_family_invariant`).
What is **missing** is the decomposition `g = ω · (standard monomial similarity)` (needs
`O/Ω` of order `≤ 4`, spinor norm/Dickson invariant, representatives `h_1(t)`, reflection).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData

variable {K : Type} [Field K]

/-- A semilinear similarity pair is *standard* if its linear part is a block-monomial matrix:
on the hyperbolic indices (`hyp i`) it is a monomial matrix with underlying permutation `π ∈ P`,
and on the remaining (tail) indices it is an arbitrary block. -/
@[expose] def IsBlockMonomial {ι : Type} {d : ℕ} (e : ι ≃ Fin d) (hyp : ι → Prop)
    (P : Set (Equiv.Perm ι)) (s : coordinateSemilinearGroup d K) : Prop :=
  ∃ π ∈ P, ∀ i j : ι, ((s.left : Matrix (Fin d) (Fin d) K) (e i) (e j)) ≠ 0 →
    (hyp i ∧ j = π i) ∨ (¬ hyp i ∧ ¬ hyp j)

/-- Standard automorphisms of `PΩ(Q)`: conjugation by a standard similarity pair. -/
@[expose] def stdOrth {ι : Type} {d : ℕ} (Q : QuadraticForm K (Fin d → K)) (e : ι ≃ Fin d)
    (hyp : ι → Prop) (P : Set (Equiv.Perm ι)) : Set (MulAut (matrixProjectiveDerived Q)) :=
  {γ | ∃ s : similarityPairs Q, IsBlockMonomial e hyp P s.val ∧
    γ = matrixProjectiveConjugationHom Q s}

/-- Hyperbolic indices of the odd model `Fin n ⊕ Fin n ⊕ Unit`. -/
@[expose] def oddHyp (n : ℕ) : (Fin n ⊕ Fin n ⊕ Unit) → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- Hyperbolic indices of the minus model `Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2`. -/
@[expose] def minusHyp (n : ℕ) : (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- Standard automorphisms of `PΩ_{2n+1}(q)`: diagonal on the hyperbolic part, arbitrary scalar
on the tail line, times a field automorphism. -/
@[expose] noncomputable def pOmegaOddStd (n : ℕ) (K : Type) [Field K] :=
  stdOrth (coordinateQuadOdd n K) (oddIndexEquiv n) (oddHyp n) {1}

/-- Standard automorphisms of `PΩ⁺_{2n}(q)`: diagonal, with the graph automorphism swapping the
last hyperbolic pair. -/
@[expose] noncomputable def pOmegaPlusStd (n : ℕ) (i : Fin n) (K : Type) [Field K] :=
  stdOrth (coordinateQuadPlus n K) (plusIndexEquiv n) (fun _ => True)
    {1, Equiv.swap (Sum.inl i) (Sum.inr i)}

/-- Standard automorphisms of `PΩ⁻_{2n}(q)`: diagonal on the hyperbolic part, arbitrary block on
the anisotropic plane. -/
@[expose] noncomputable def pOmegaMinusStd (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] (b c : K) :=
  stdOrth (coordinateQuadMinus n K hn b c) (minusIndexEquiv n hn) (minusHyp n) {1}

end NikolovSegal.Quasisimple.LargeField.AutForm
