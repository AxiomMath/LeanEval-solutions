module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnArithmeticNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnArithmeticDensity
open Complex AllCuspLogPackets AllCuspCellCode AllCuspColumnArithmeticNormalization
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma norm_square_positive_cpow {a : ℝ} (ha : 0<a) (s : ℂ) :
    ‖(a:ℂ)^s‖^2=a^(2*s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha,←Real.rpow_natCast,←Real.rpow_mul ha.le]
  congr 1
  ring

/-- Exact archimedean density; the nonzero Fourier mode has unit modulus on the critical line. -/
lemma norm_sq_prefactor (j : SingularCusp χ) (t : ℝ) {n : ℤ} (hn : n≠0) :
    ‖prefactor χ j ((1/2:ℂ)+I*t) n‖^2=
      (width χ j:ℝ)/(q:ℝ)^2*Real.cosh (Real.pi*t) := by
  have hw : 0<(width χ j:ℝ) := by exact_mod_cast (width χ j).pos
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  have hnR : 0<(↑|n|:ℝ) := by exact_mod_cast abs_pos.mpr hn
  have hwc : (width χ j:ℂ)=((width χ j:ℝ):ℂ) := by simp only [Complex.ofReal_natCast]
  have hnc : (↑|n|:ℂ)=((↑|n|:ℝ):ℂ) := by simp only [Complex.ofReal_intCast]
  unfold prefactor
  simp only [norm_div,norm_mul,mul_pow,div_pow]
  rw [hwc,hnc,norm_square_positive_cpow hw,norm_square_positive_cpow Real.pi_pos,
    norm_square_positive_cpow hnR,GammaImaginaryNorm.norm_sq_half]
  simp only [Complex.add_re,Complex.neg_re,
    Complex.div_ofNat_re,one_re,Complex.mul_re,I_re,I_im,ofReal_re,ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,Complex.sub_re]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [hw.ne',hq,Real.pi_ne_zero,(Real.cosh_pos (Real.pi*t)).ne']

lemma norm_sq_amplitude (j : SingularCusp χ) (t : ℝ) {n : ℤ} (hn : n≠0) :
    ‖AllCuspColumnBesselCoefficient.amplitude χ j ((1/2:ℂ)+I*t) n hn‖^2=
      ((width χ j:ℝ)/(q:ℝ)^2*Real.cosh (Real.pi*t))*
        ‖arithmeticSum χ j (conj ((1/2:ℂ)+I*t)) (-n) (neg_ne_zero.mpr hn)‖^2 := by
  rw [amplitude_eq,norm_mul,mul_pow,Complex.norm_conj,norm_sq_prefactor χ j t hn]

end DirichletWeylBound.AllCuspColumnArithmeticDensity
