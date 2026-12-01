module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorTranslation
open UpperHalfPlane TernaryTraceZero TernaryThetaOddDual TernaryThetaOddDiscriminant
open TernaryThetaOddCosetArithmetic TernaryThetaOddVectorKernel TernaryThetaCosetTranslation
open TernaryThetaOddSchwartz

/-- Exact target T phase on every actual auxiliary discriminant coset. -/
def tPhase (N : ℕ) (r : Residues N) : ℂ := e (quadratic (realParameter N (representative N r)))

lemma tPhase_point (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ) :
    e (quadratic (point N r w))=tPhase N r := by
  apply e_eq_of_integral_sub
  unfold point
  rw [quadratic_realParameter,quadratic_realParameter]
  refine ⟨representative N r 0*w 0+9*w 0^2+representative N r 1*w 2+
    representative N r 2*w 1+(N:ℤ)*w 1*w 2,?_⟩
  exact_mod_cast quadratic_shift N (representative N r) w

lemma test_translate (z τ : ℍ) (w : Fin 3 → ℝ) :
    test z (translate τ) w=e (quadratic w)*test z τ w := by
  simp only [test_apply,translate_re,translate_im,scalarTerm_translate]
  ring

lemma term_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) (w : Fin 3 → ℤ) :
    term N r z (translate τ) w=tPhase N r*term N r z τ w := by
  rw [term,test_translate,tPhase_point,term]

lemma raw_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    raw N r z (translate τ)=tPhase N r*raw N r z τ := by
  unfold raw
  simp_rw [term_translate]
  exact tsum_mul_left

lemma normalized_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    normalized N r z (translate τ)=tPhase N r*normalized N r z τ := by
  rw [normalized,translate_im,raw_translate,normalized]
  ring

lemma tPhase_formula (N : ℕ) (r : Residues N) :
    tPhase N r=e ((representative N r 0:ℝ)^2/36+
      (representative N r 1:ℝ)*(representative N r 2:ℝ)/(N:ℝ)) := by
  unfold tPhase
  rw [quadratic_realParameter,quadratic_parameter]
  push_cast
  rfl

end DirichletWeylBound.TernaryThetaOddVectorTranslation
