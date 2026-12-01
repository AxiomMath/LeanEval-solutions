module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenSpectralGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenBilinear
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (b : Basis χ)

/-- Actual products of the even cusp coefficients, with the right vector first. -/
def cuspProduct (F G : DomainL2 q) (j : b.ι) : ℂ :=
  if b.parity j=1 then OriginalPoincareParseval.coefficient χ b.e F j*
    conj (OriginalPoincareParseval.coefficient χ b.e G j) else 0

lemma cuspProduct_eq (F G : DomainL2 q) (j : b.ι) : cuspProduct b F G j=
    OriginalPoincareParseval.coefficient χ b.e (evenPart χ F) j*
      conj (OriginalPoincareParseval.coefficient χ b.e (evenPart χ G) j) := by
  classical
  rw [OriginalEvenBasis.coefficient_eq,OriginalEvenBasis.coefficient_eq]
  split_ifs <;> simp [cuspProduct, *]

/-- Absolute convergence of the genuine two-vector even cusp coefficient products. -/
lemma summable_norm (F G : DomainL2 q) : Summable (fun j => ‖cuspProduct b F G j‖) := by
  simpa only [cuspProduct_eq] using
    OriginalPoincareParseval.absolute_series χ b.e (evenPart χ F) (evenPart χ G)

omit [NeZero q] in
/-- Actual complex even pairing is half the sum of the same and reflected pairings. -/
lemma half_inner (F G : DomainL2 q) :
    inner ℂ (evenPart χ G) (evenPart χ F)=
      (inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2 := by
  rw [OriginalEvenHilbert.inner_even_left,OriginalEvenHilbert.idempotent,
    evenPart,inner_smul_right,inner_add_right]
  ring

/-- Full even sesquilinear Parseval identity, retaining the actual residual inner product. -/
theorem identity (hχ : χ^2≠1) (F G : DomainL2 q) :
    (inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2=
      (∑'j,cuspProduct b F G j)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,inner ℂ (OriginalFrickeChannel.standardTransform χ hχ G t)
        (OriginalFrickeChannel.standardTransform χ hχ F t))+
      inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
        (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)) := by
  rw [←half_inner]
  simpa only [cuspProduct_eq,OriginalEvenFrickeChannel.standard_evenPart] using
    OriginalFrickeChannelParseval.inner_identity χ hχ b.e (evenPart χ F) (evenPart χ G)

/-- Cauchy--Schwarz controls the true complex residual without any sign or vanishing assertion. -/
lemma residual_bound (hχ : χ^2≠1) (F G : DomainL2 q) :
    ‖inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
      (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F))‖≤
      ‖OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G)‖*
      ‖OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)‖ := norm_inner_le_norm _ _

end DirichletWeylBound.OriginalEvenBilinear
