module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorCharacters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorIsometry
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorPhase TernaryThetaRectangularVectorCharacters

/-- The exact positive phase matrix occurring in the actual odd theta S law. -/
def transform (A N : ℕ) [NeZero A] [NeZero N] (U : Residues A N→ℂ) (r : Residues A N) : ℂ :=
  ∑s : Residues A N,sPhase A N r s*U s

lemma transform_hermitian (A N : ℕ) [NeZero A] [NeZero N] (U B : Residues A N→ℂ) :
    (∑r : Residues A N,transform A N U r*star (transform A N B r))=
      2*(A:ℂ)^2*(N:ℂ)^2*∑s : Residues A N,U s*star (B s) := by
  classical
  simp only [transform,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  have h (r s t : Residues A N) :
      sPhase A N r s*U s*(star (B t)*star (sPhase A N r t))=
        (sPhase A N r s*star (sPhase A N r t))*(U s*star (B t)) := by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext t
    rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,sPhase_orthogonality]
  simp

lemma transform_normSq (A N : ℕ) [NeZero A] [NeZero N] (U : Residues A N→ℂ) :
    (∑r : Residues A N,Complex.normSq (transform A N U r))=
      2*(A:ℝ)^2*(N:ℝ)^2*∑s : Residues A N,Complex.normSq (U s) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simpa only [Complex.star_def,mul_comm] using transform_hermitian A N U U

lemma transform_norm_sq (A N : ℕ) [NeZero A] [NeZero N] (U : Residues A N→ℂ) :
    (∑r : Residues A N,‖transform A N U r‖^2)=2*(A:ℝ)^2*(N:ℝ)^2*∑s : Residues A N,‖U s‖^2 := by
  simpa only [Complex.normSq_eq_norm_sq] using transform_normSq A N U

end DirichletWeylBound.TernaryThetaRectangularVectorIsometry
