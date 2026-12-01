module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinHeckeReality
open Complex
open scoped ComplexConjugate

lemma shifted (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (EisensteinHecke.shifted q χ t n)=EisensteinHecke.shifted q χ⁻¹ (-t) n := by
  have hp : conj ((n:ℂ)^(-I*(t:ℂ)))=(n:ℂ)^(I*(t:ℂ)) := by
    have h := Complex.conj_cpow (n : ℂ) (I*(t:ℂ)) (by simp [Real.pi_ne_zero.symm])
    simpa using h.symm
  simp only [EisensteinHecke.shifted,map_mul,hp,Complex.ofReal_neg,mul_neg]
  rw [show conj (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) from MulChar.star_apply' χ _]
  ring

/-- The primitive inverse-pair convolution has real coefficients at every real spectral parameter. -/
lemma coefficient (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (EisensteinHecke.coefficient q χ t n)=EisensteinHecke.coefficient q χ t n := by
  calc
    _=LSeries.convolution (EisensteinHecke.shifted q χ⁻¹ (-t))
        (EisensteinHecke.shifted q χ t) n := by
      simp only [EisensteinHecke.coefficient,LSeries.convolution_def,map_sum,map_mul,
        shifted,inv_inv,neg_neg]
    _=_ := by simp only [EisensteinHecke.coefficient,LSeries.convolution,mul_comm]

end DirichletWeylBound.EisensteinHeckeReality
