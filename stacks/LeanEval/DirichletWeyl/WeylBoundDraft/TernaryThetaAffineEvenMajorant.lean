module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenMajorant
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenMajorant
open UpperHalfPlane Complex TernaryThetaLattice
open TernaryThetaAffineEvenFinite

open TernaryThetaRamifiedEvenMajorant (height height_im height_re continuous_height positive_raw)

variable {q : ℕ} [NeZero q]

/-- Original ramified sum is dominated by the unweighted positive kernel on the same lattice. -/
lemma raw_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    ‖raw χ z τ‖≤‖TernaryThetaKernel.raw (q*q) z (height τ)‖ := by
  rw [positive_raw]
  exact (norm_tsum_le_tsum_norm (summable_term χ z τ).norm).trans
    ((summable_term χ z τ).norm.tsum_le_tsum (norm_term_le χ z τ)
      (TernaryThetaKernel.summable_norm z τ))

/-- Exact sqrt(v) allows reuse of the genuine zero-coset pairing bounds. -/
lemma normalized_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    ‖normalized χ z τ‖≤‖TernaryThetaCosetKernel.normalized (q*q) 0 z (height τ)‖ := by
  rw [normalized,TernaryThetaCosetKernel.normalized,TernaryThetaCosetRegularity.raw_zero,
    height_im,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (raw_le χ z τ) (norm_nonneg _)

end DirichletWeylBound.TernaryThetaAffineEvenMajorant
