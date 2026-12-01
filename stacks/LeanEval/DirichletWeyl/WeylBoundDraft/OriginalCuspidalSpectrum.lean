module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveEigenbasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLaplacianEigenvector
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventParameter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalSpectrum
open CompactQuotientL2 EffectiveNebentypus OriginalCuspidalResolvent
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A genuine Hilbert eigenbasis for the ORIGINAL quotient Laplacian on the unchanged cusp space.
The only conditional input is explicitly the original full-resolvent invariance. -/
theorem exists_basis (hInv : Invariant χ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
      (μ : ι → ℝ), ∀ i,
      0 < μ i ∧ μ i ≤ 1 ∧ 0 ≤ (μ i)⁻¹ - 1 ∧
      AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (b i).val =
        (μ i : ℂ) • (b i).val ∧
      ∃ hd : (b i).val ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
        AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨(b i).val,hd⟩ =
          (((μ i)⁻¹ - 1 : ℝ) : ℂ) • (b i).val := by
  obtain ⟨ι,b,μ,hμ⟩ := CompactPositiveEigenbasis.exists_basis (restriction χ hInv)
    (compact χ hInv) (injective χ hInv) (positive χ hInv) (norm_le_one χ hInv)
  refine ⟨ι,b,μ,fun i => ?_⟩
  obtain ⟨hpos,hle,he⟩ := hμ i
  have he' : AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (b i).val =
      (μ i : ℂ) • (b i).val := congrArg Subtype.val he
  exact ⟨hpos,hle,OriginalLaplacianEigenvector.shifted_nonnegative hpos hle,he',
    OriginalLaplacianEigenvector.transfer (character χ) (norm_character χ)
      (b i).val (μ i) hpos.ne' he'⟩

/-- The actual parameter-six invariance producer suffices for the same original eigenbasis. -/
theorem exists_basis_of_six
    (h6 : ∀ f ∈ CuspidalZeroModeClosed.closedSubmodule χ,
      AutomorphicVariationalResolvent.resolvent (character χ) (norm_character χ)
        6 (by norm_num) f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
      (lam : ι → ℝ), ∀ i, 0 ≤ lam i ∧
      ∃ hd : (b i).val ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
        AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨(b i).val,hd⟩ =
          (lam i : ℂ) • (b i).val := by
  obtain ⟨ι,b,μ,hμ⟩ := exists_basis χ (OriginalResolventParameter.cuspidal_one_of_six χ h6)
  exact ⟨ι,b,fun i => (μ i)⁻¹-1,fun i => ⟨(hμ i).2.2.1,(hμ i).2.2.2.2⟩⟩

end DirichletWeylBound.OriginalCuspidalSpectrum
