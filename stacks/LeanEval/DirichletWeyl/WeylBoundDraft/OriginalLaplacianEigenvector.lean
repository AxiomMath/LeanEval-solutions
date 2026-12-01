module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLaplacianEigenvector
open HyperbolicQuotient CompactQuotientL2 AutomorphicLaplacian
variable {q : ℕ} [NeZero q] (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- A nonzero resolvent eigenvalue puts its vector in the ORIGINAL operator domain. -/
theorem transfer (e : DomainL2 q) (μ : ℝ) (hμ : μ ≠ 0)
    (he : baseResolvent ρ hρ e = (μ : ℂ) • e) :
    ∃ hd : e ∈ Domain ρ hρ,
      laplacian ρ hρ ⟨e, hd⟩ = ((μ⁻¹ - 1 : ℝ) : ℂ) • e := by
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hr : baseResolvent ρ hρ ((μ : ℂ)⁻¹ • e) = e := by
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hμC, one_smul]
  have hd : e ∈ Domain ρ hρ := ⟨(μ : ℂ)⁻¹ • e, hr⟩
  refine ⟨hd, ?_⟩
  have ha := ResolventOperator.apply_of_resolvent_eq (baseResolvent ρ hρ)
    (base_injective ρ hρ) hr hd
  apply ha.trans
  rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul, one_smul]

/-- The reciprocal shift of a positive contraction eigenvalue is nonnegative. -/
theorem shifted_nonnegative {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : 0 ≤ μ⁻¹ - 1 := by
  apply sub_nonneg.mpr
  exact (one_le_inv₀ hμ).mpr hμ1

end DirichletWeylBound.OriginalLaplacianEigenvector
