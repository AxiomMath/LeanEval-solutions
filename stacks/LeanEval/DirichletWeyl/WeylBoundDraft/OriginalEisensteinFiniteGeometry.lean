module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEisensteinFiniteGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEisensteinFiniteGeometry
open Complex MeasureTheory Set PoincareDomainL2 OriginalEisensteinFiniteGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℤ) (φ : κ → ℝ → ℂ)
  (hφ : ∀i,Continuous (φ i)) {l u : ℝ} (hl : 0<l)
  (hs : ∀i,Function.support (φ i)⊆Icc l u)

/-- Literal finite diagonal-plus-Kloosterman Gram matrix with all amplitudes and both indices. -/
def geometricMatrix : ℂ := ∑j∈s,∑i∈s,conj (a j)*a i*
  ((if n i=n j then ∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel (φ i) (φ j) y else 0)+
    ∑C∈PoincareGram.levelCutoff q l l hl hl,
      PoincareGram.gramCoefficient χ (n i) (n j) ((PoincareFourier.levelModulusEquiv q).symm C)*
        ∫y in Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel (n i) (n j) (φ i) (φ j) (C.val:ℝ) y v)

/-- The actual finite Kloosterman matrix is the exact original squared norm. -/
theorem norm_sq_eq : ‖vector χ s a n φ hφ hl hs‖^2=(geometricMatrix χ s a n φ hl).re := by
  rw [norm_sq_geometric χ s a n φ hφ hl hs]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [PoincareGram.gram_finite_expansion_level_moduli χ (n i) (n j) (φ i) (φ j)
    (hφ i) (hφ j) hl hl (hs i) (hs j)]

include hχ in
/-- Actual finite-family cusp and continued-Eisenstein densities are dominated by the literal
finite geometric Kloosterman expression. All convergence is supplied by the original Hilbert space. -/
theorem spectral_bound {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    (∑'j,‖∑i∈s,a i*OriginalPoincareParseval.coefficient χ e
      (value χ (n i) (φ i) (hφ i) hl (hs i)) j‖^2)+
      (2*Real.pi)⁻¹*(∫t : ℝ,‖density χ s a n φ hφ hl hs t‖^2) ≤
      (geometricMatrix χ s a n φ hl).re := by
  rw [← norm_sq_eq χ s a n φ hφ hl hs,norm_sq_geometric χ s a n φ hφ hl hs]
  exact OriginalEisensteinFiniteGram.bessel χ hχ s a n φ hφ hl hs e

end DirichletWeylBound.OriginalEisensteinFiniteGeometry
