module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalInvariance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalEigenbasis
open CompactQuotientL2 EffectiveNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual unchanged cuspidal Hilbert space has an unconditional original Laplacian eigenbasis. -/
theorem exists_basis :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
      (lam : ι → ℝ), ∀ i, 0 ≤ lam i ∧
      ∃ hd : (b i).val ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
        AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨(b i).val,hd⟩ =
          (lam i : ℂ) • (b i).val :=
  OriginalCuspidalSpectrum.exists_basis_of_six χ (OriginalCuspidalInvariance.resolvent_six χ)

end DirichletWeylBound.OriginalCuspidalEigenbasis
