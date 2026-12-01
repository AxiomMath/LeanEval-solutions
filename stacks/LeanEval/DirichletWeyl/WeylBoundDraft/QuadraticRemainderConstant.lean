module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveStructure
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedAFEVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortAFEVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticRemainderConstant
open Complex CompactQuotientL2 OriginalReflectionParity QuadraticConstantVector
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
include hχ

/-- The actual cusp-complement projection preserves the constant pairing in the quadratic branch. -/
lemma inner_remainder (F : DomainL2 q) :
    inner ℂ (oneVector q) (OriginalPoincareParseval.remainder χ F)=inner ℂ (oneVector q) F := by
  rw [OriginalPoincareParseval.remainder,inner_sub_right,
    QuadraticCuspidalSynthesis.constant_inner χ hχ _ (OriginalPoincareParseval.project χ F).property,
    sub_zero]

/-- Taking the original even part does not change its actual constant pairing. -/
lemma inner_even (F : DomainL2 q) : inner ℂ (oneVector q) (evenPart χ F)=inner ℂ (oneVector q) F :=
  OriginalEvenHilbert.inner_even_of_even χ _ F (QuadraticPositiveStructure.reflection_one χ hχ)

lemma inner_even_remainder (F : DomainL2 q) :
    inner ℂ (oneVector q) (OriginalPoincareParseval.remainder χ (evenPart χ F))=
      inner ℂ (oneVector q) F := by
  rw [inner_remainder χ hχ,inner_even χ hχ]

/-- Every literal LOW AFE vector's even cusp remainder lies in the constant-orthogonal space. -/
lemma low (T : ℝ) (hT : 0<T) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) :
    inner ℂ (oneVector q) (OriginalPoincareParseval.remainder χ
      (evenPart χ (OriginalWeightedAFEVector.vector T hT χ j hj x hx n hn)))=0 := by
  rw [inner_even_remainder χ hχ]
  exact QuadraticWeightedAFEVector.inner_one T hT χ hχ j hj x hx n hn

/-- The independent SHORT AFE vector has the same exact constant orthogonality. -/
lemma short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j)
    (x : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    inner ℂ (oneVector q) (OriginalPoincareParseval.remainder χ
      (evenPart χ (OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ j hj x hx n hn)))=0 := by
  rw [inner_even_remainder χ hχ]
  exact QuadraticWeightedShortAFEVector.inner_one T Δ hΔ hT χ hχ j hj x hx n hn

end DirichletWeylBound.QuadraticRemainderConstant
