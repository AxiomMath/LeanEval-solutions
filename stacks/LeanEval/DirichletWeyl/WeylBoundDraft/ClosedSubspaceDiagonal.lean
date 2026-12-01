module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedSubspaceParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClosedSubspaceDiagonal
open Complex ClosedSubspaceParseval
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (S : ClosedSubmodule ℂ E)

lemma remainder_self (x : E) : inner ℂ (remainder S x) (remainder S x)=(‖remainder S x‖^2:ℝ) := by
  apply Complex.ext
  · exact (norm_sq_eq_re_inner (𝕜:=ℂ) (remainder S x)).symm
  · exact inner_self_im (𝕜:=ℂ) (remainder S x)

/-- The diagonal complement is nonnegative, yielding the genuine Bessel inequality. -/
theorem diagonal_identity {ι : Type*} (b : HilbertBasis ι ℂ S) (x : E) :
    ‖x‖^2=(∑'i,‖coefficient S b x i‖^2)+‖remainder S x‖^2 := by
  have h := congrArg Complex.re (gram_identity S b x x)
  simp only [Complex.mul_conj',← Complex.ofReal_pow] at h
  rw [← Complex.ofReal_tsum] at h
  have hx : (inner ℂ x x).re=‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  have hr : (inner ℂ (remainder S x) (remainder S x)).re=‖remainder S x‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) (remainder S x)).symm
  rw [Complex.add_re,hx,hr,Complex.ofReal_re] at h
  exact h

theorem bessel {ι : Type*} (b : HilbertBasis ι ℂ S) (x : E) :
    (∑'i,‖coefficient S b x i‖^2)≤‖x‖^2 := by
  rw [diagonal_identity S b x]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.ClosedSubspaceDiagonal
