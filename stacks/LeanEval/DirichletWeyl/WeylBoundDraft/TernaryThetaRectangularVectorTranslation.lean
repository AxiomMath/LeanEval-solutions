module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorTranslation
open UpperHalfPlane TernaryTraceZero TernaryThetaRectangularDual TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorKernel TernaryThetaCosetTranslation
open TernaryThetaOddSchwartz

/-- Exact target T phase on every actual rectangular discriminant coset. -/
def tPhase (M N : ℕ) (r : Residues M N) : ℂ := e (quadratic (realParameter M N (representative M N r)))

lemma tPhase_point (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (w : Fin 3 → ℤ) :
    e (quadratic (point M N r w))=tPhase M N r := by
  apply e_eq_of_integral_sub
  unfold point
  rw [quadratic_realParameter,quadratic_realParameter]
  refine ⟨representative M N r 0*w 0+(M:ℤ)^2*w 0^2+representative M N r 1*w 2+
    representative M N r 2*w 1+(N:ℤ)*w 1*w 2,?_⟩
  exact_mod_cast quadratic_shift M N (representative M N r) w

lemma test_translate (z τ : ℍ) (w : Fin 3 → ℝ) :
    test z (translate τ) w=e (quadratic w)*test z τ w := by
  simp only [test_apply,translate_re,translate_im,scalarTerm_translate]
  ring

lemma term_translate (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) (w : Fin 3 → ℤ) :
    term M N r z (translate τ) w=tPhase M N r*term M N r z τ w := by
  rw [term,test_translate,tPhase_point,term]

lemma raw_translate (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) :
    raw M N r z (translate τ)=tPhase M N r*raw M N r z τ := by
  unfold raw
  simp_rw [term_translate]
  exact tsum_mul_left

lemma normalized_translate (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) :
    normalized M N r z (translate τ)=tPhase M N r*normalized M N r z τ := by
  rw [normalized,translate_im,raw_translate,normalized]
  ring

lemma tPhase_formula (M N : ℕ) (r : Residues M N) :
    tPhase M N r=e ((representative M N r 0:ℝ)^2/(4*(M:ℝ)^2)+
      (representative M N r 1:ℝ)*(representative M N r 2:ℝ)/(N:ℝ)) := by
  unfold tPhase
  rw [quadratic_realParameter,quadratic_parameter]
  push_cast
  rfl

end DirichletWeylBound.TernaryThetaRectangularVectorTranslation
