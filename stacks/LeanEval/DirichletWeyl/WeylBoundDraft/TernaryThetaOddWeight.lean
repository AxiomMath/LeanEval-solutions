module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddTarget

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddWeight
open UpperHalfPlane TernaryThetaOddTarget TernaryThetaFourierInversion TernaryThetaFourierIntegral

lemma cpow_half_square (z : ℂ) : (z^(1/2:ℂ))^2=z := by
  rw [←Complex.cpow_mul_nat]
  norm_num

lemma factor_square (τ : ℍ) : (factor τ)^2=Complex.I/(2*(τ:ℂ)^2*star (τ:ℂ)) := by
  unfold factor
  rw [mul_pow,←Finset.prod_pow]
  simp_rw [cpow_half_square]
  rw [Fin.prod_univ_three,coefficient_one,coefficient_zero,coefficient_two]
  have ht := τ.ne_zero
  have hb : star (τ:ℂ)≠0 := by simpa using ht
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  simp

lemma odd_factor_inverted_square (τ : ℍ) :
    (factor (inverted τ)/star ((inverted τ):ℂ))^2=
      -Complex.I*(τ:ℂ)^2*(star (τ:ℂ))^3/2 := by
  rw [div_pow,factor_square,inverted_coe]
  simp only [star_neg,star_inv₀]
  have ht := τ.ne_zero
  have hb : star (τ:ℂ)≠0 := by simpa using ht
  field_simp

lemma sFactor_square (a : ℝ) (N : ℕ) [NeZero N] (τ : ℍ) :
    (sFactor a N τ)^2=
      ((((inverted τ).im^a/τ.im^a:ℝ):ℂ)^2)*Complex.I*(τ:ℂ)^2*(star (τ:ℂ))^3/(6*(N:ℂ)^2) := by
  rw [sFactor,mul_pow,mul_pow,odd_factor_inverted_square]
  simp only [mul_pow,div_pow,Complex.ofReal_div]
  have hs : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [Complex.I_sq,hs]
  ring

lemma height_three_half_square (y : ℝ) (hy : 0<y) : (y^(3/2:ℝ))^2=y^3 := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hy.le]
  norm_num

lemma inverted_height_ratio (τ : ℍ) : (inverted τ).im/τ.im=(Complex.normSq (τ:ℂ))⁻¹ := by
  change ((inverted τ:ℂ).im)/τ.im=_
  rw [inverted_coe]
  simp only [UpperHalfPlane.im,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  have ht : (τ:ℂ).im≠0 := τ.im_pos.ne'
  field_simp

/-- The conventional negative-half-weight height normalization has this exact automorphy square. -/
lemma sFactor_three_half_square (N : ℕ) [NeZero N] (τ : ℍ) :
    (sFactor (3/2) N τ)^2=Complex.I/(6*(N:ℂ)^2*(τ:ℂ)) := by
  rw [sFactor_square]
  have hv : (((inverted τ).im^(3/2:ℝ)/τ.im^(3/2:ℝ))^2)=
      (Complex.normSq (τ:ℂ))⁻¹^3 := by
    rw [div_pow,height_three_half_square _ (inverted τ).im_pos,height_three_half_square _ τ.im_pos,
      ←div_pow,inverted_height_ratio]
  have hv' : ((((inverted τ).im^(3/2:ℝ)/τ.im^(3/2:ℝ):ℝ):ℂ)^2)=
      ((Complex.normSq (τ:ℂ):ℂ)⁻¹)^3 := by exact_mod_cast hv
  rw [hv',Complex.normSq_eq_conj_mul_self]
  have ht := τ.ne_zero
  have hb : star (τ:ℂ)≠0 := by simpa using ht
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  simp only [Complex.star_def] at hb ⊢
  field_simp

/-- The frozen v*raw normalization instead has the conjugate positive-half-weight square. -/
lemma sFactor_one_square (N : ℕ) [NeZero N] (τ : ℍ) :
    (sFactor 1 N τ)^2=Complex.I*star (τ:ℂ)/(6*(N:ℂ)^2) := by
  rw [sFactor_square]
  simp only [Real.rpow_one,inverted_height_ratio,Complex.ofReal_inv]
  rw [Complex.normSq_eq_conj_mul_self]
  have ht := τ.ne_zero
  have hb : (starRingEnd ℂ) (τ:ℂ)≠0 := by simpa using ht
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  simp only [Complex.star_def]
  field_simp

lemma height_three_half (y : ℝ) (hy : 0<y) : y^(3/2:ℝ)=Real.sqrt y*y := by
  rw [show (3/2:ℝ)=1/2+1 by ring,Real.rpow_add hy,Real.rpow_one,Real.sqrt_eq_rpow]

/-- The two proved target normalizations are related by the literal square-root height. -/
lemma heightNormalized_three_half (N : ℕ) (z τ : ℍ) :
    heightNormalized (3/2) N z τ=(Real.sqrt τ.im:ℂ)*TernaryThetaOddFinite.normalized N z τ := by
  rw [heightNormalized,height_three_half _ τ.im_pos,TernaryThetaOddFinite.normalized]
  push_cast
  ring

end DirichletWeylBound.TernaryThetaOddWeight
