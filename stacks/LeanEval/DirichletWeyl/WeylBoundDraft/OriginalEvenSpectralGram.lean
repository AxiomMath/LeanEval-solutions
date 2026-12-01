module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenFrickeChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenSpectralGram
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (b : Basis χ) (hχ : χ^2 ≠ 1)

/-- Exact original even Gram; the selected density is unchanged and the actual residual is retained. -/
theorem identity (F : DomainL2 q) :
    (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 =
      (∑' i, OriginalEvenBasis.term b F i) +
      (2*Real.pi)⁻¹ * (∫ t : ℝ, ‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2) +
      ‖OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)‖^2 := by
  rw [← OriginalEvenHilbert.norm_even_sq χ F]
  simpa only [OriginalEvenBasis.term_eq, OriginalEvenFrickeChannel.standard_evenPart] using
    OriginalFrickeChannelParseval.norm_sq_identity χ hχ b.e (evenPart χ F)

/-- Both genuine spectral contributions are bounded by the exact even-projected geometry. -/
theorem joint_bessel (F : DomainL2 q) :
    (∑' i, OriginalEvenBasis.term b F i) +
      (2*Real.pi)⁻¹ * (∫ t : ℝ, ‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2) ≤
        (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  rw [identity b hχ F]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma finite_bessel (F : DomainL2 q) (J : Finset b.ι) :
    (∑ i ∈ J, OriginalEvenBasis.term b F i) +
      (2*Real.pi)⁻¹ * (∫ t : ℝ, ‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2) ≤
        (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  have hs := (OriginalEvenBasis.summable b F).sum_le_tsum J
    (fun i _ => OriginalEvenBasis.term_nonneg b F i)
  have hb := joint_bessel b hχ F
  linarith

/-- The full genuine even cutoff includes ordinary and exceptional eigenvalues and the selected channel. -/
lemma cutoff_bessel (F : DomainL2 q) (L : ℝ) (hL : 0 ≤ L) :
    (∑ i ∈ b.evenCutoff L hL, ‖OriginalPoincareParseval.coefficient χ b.e F i‖^2) +
      (2*Real.pi)⁻¹ * (∫ t : ℝ, ‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2) ≤
        (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  have hs : (∑ i ∈ b.evenCutoff L hL, ‖OriginalPoincareParseval.coefficient χ b.e F i‖^2) =
      ∑ i ∈ b.evenCutoff L hL, OriginalEvenBasis.term b F i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [OriginalEvenBasis.term, ite_eq_left ((b.mem_evenCutoff L hL i).mp hi).2]
  rw [hs]
  exact finite_bessel b hχ F _

end DirichletWeylBound.OriginalEvenSpectralGram
