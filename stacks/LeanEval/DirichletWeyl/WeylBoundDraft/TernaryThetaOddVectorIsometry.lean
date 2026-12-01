module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorCharacters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorIsometry
open TernaryThetaOddDiscriminant TernaryThetaOddVectorPhase TernaryThetaOddVectorCharacters

/-- The exact positive phase matrix occurring in the actual odd theta S law. -/
def transform (N : ℕ) [NeZero N] (A : Residues N→ℂ) (r : Residues N) : ℂ :=
  ∑s : Residues N,sPhase N r s*A s

lemma transform_hermitian (N : ℕ) [NeZero N] (A B : Residues N→ℂ) :
    (∑r : Residues N,transform N A r*star (transform N B r))=
      18*(N:ℂ)^2*∑s : Residues N,A s*star (B s) := by
  classical
  simp only [transform,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  have h (r s t : Residues N) :
      sPhase N r s*A s*(star (B t)*star (sPhase N r t))=
        (sPhase N r s*star (sPhase N r t))*(A s*star (B t)) := by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext t
    rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,sPhase_orthogonality]
  simp

lemma transform_normSq (N : ℕ) [NeZero N] (A : Residues N→ℂ) :
    (∑r : Residues N,Complex.normSq (transform N A r))=
      18*(N:ℝ)^2*∑s : Residues N,Complex.normSq (A s) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simpa only [Complex.star_def,mul_comm] using transform_hermitian N A A

lemma transform_norm_sq (N : ℕ) [NeZero N] (A : Residues N→ℂ) :
    (∑r : Residues N,‖transform N A r‖^2)=18*(N:ℝ)^2*∑s : Residues N,‖A s‖^2 := by
  simpa only [Complex.normSq_eq_norm_sq] using transform_normSq N A

end DirichletWeylBound.TernaryThetaOddVectorIsometry
