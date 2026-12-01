module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHecke
public import Mathlib.NumberTheory.MulChar.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinCoefficientReality
open Complex EisensteinHecke
open scoped ComplexConjugate

/-- Conjugation interchanges the two genuine shifted characters at every natural index. -/
lemma shifted_conj (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (shifted q χ t n)=shifted q χ⁻¹ (-t) n := by
  have hp : conj ((n:ℂ)^(-I*(t:ℂ)))=(n:ℂ)^(I*(t:ℂ)) := by
    simpa only [map_mul,conj_I,conj_ofReal,map_natCast,neg_mul] using
      (Complex.conj_cpow (n:ℂ) (I*(t:ℂ)) (by simp [Real.pi_ne_zero.symm])).symm
  simp only [shifted,map_mul,hp]
  rw [show conj (χ (n:ZMod q))=χ⁻¹ (n:ZMod q) from MulChar.star_apply' χ (n:ZMod q)]
  congr 2
  push_cast
  ring

/-- The true selected Eisenstein coefficients are real; convolution commutativity supplies the reindexing. -/
lemma coefficient_conj (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (coefficient q χ t n)=coefficient q χ t n := by
  calc
    _ = LSeries.convolution (shifted q χ⁻¹ (-t)) (shifted q χ t) n := by
      simp only [coefficient,LSeries.convolution_def,map_sum,map_mul,shifted_conj,inv_inv,neg_neg]
    _ = _ := by unfold coefficient LSeries.convolution; rw [mul_comm]

lemma coefficient_real (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ((coefficient q χ t n).re:ℂ)=coefficient q χ t n :=
  Complex.conj_eq_iff_re.mp (coefficient_conj q χ t n)

end DirichletWeylBound.EisensteinCoefficientReality
