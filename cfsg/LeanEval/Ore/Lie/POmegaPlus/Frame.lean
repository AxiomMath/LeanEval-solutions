module

public import LeanEval.Ore.Lie.POmegaPlus.Data
public import LeanEval.Ore.Lie.POmegaPlus.Peel.Induction

/-!
# The frame lemma (OPEN; research core of the Gauss step for `Ω⁺_{2n}`)

For `M ∈ GL(Fin n ⊕ Fin n)` the *bottom-right block* is `toBlocks₂₂ M` (the compression of `M` to
the maximal totally singular subspace `F = ⟨f₁..fₙ⟩` along `E = ⟨e₁..eₙ⟩`).

Math notes.  If `D = toBlocks₂₂ M` of an isometry `M` equals `L U` (unit lower × unit upper) then
`M = u v` with `u` upper, `v` lower unitriangular isometries in the hyperbolic order
(see `GaussOfFrame.lean`).  By Sourour, `D` is conjugate under `GL_n` (which embeds in the
isometry group as `bd`) to such a product as soon as `det D = 1` and `D` is non-scalar (or `D = 1`).
So the Gauss step reduces to finding *one* maximal-isotropic splitting with `det D = 1`.

For a fixed `F` and varying `E` the determinant behaves like `det(C) · Pf(X)²` (when the off-diagonal
block `C` is invertible, `X = D C⁻¹` is alternating), so `det D` is always a square times
`det C`; `g ∈ Ω` forces the class of `det C` (a spinor-norm type invariant) to be trivial.
This lemma is the only place where `g ∈ Ω` (rather than `g ∈ O`) is used.
Checked numerically for `Ω⁺_{4,6,8}(q)`, `q = 3,5,7` (random elements and involutions).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

theorem omegaPlus_frame (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedOmega (StatedQuadPlus n K))
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K),
      (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det = 1 ∧
      (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 ∨
        ∀ a : K, toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ a • 1) :=
  omegaPlus_frame_ind K n hn hq g hg hgZ

end CFSG.LeanEval.Ore
