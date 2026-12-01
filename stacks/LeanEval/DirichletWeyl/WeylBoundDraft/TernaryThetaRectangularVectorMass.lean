module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorMass
open UpperHalfPlane TernaryThetaFourierInversion TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularVectorPoisson TernaryThetaRectangularVectorIsometry
open TernaryThetaOddWeight

lemma normalizedSFactor_square (A N : ℕ) [NeZero A] [NeZero N] (τ : ℍ) :
    (normalizedSFactor A N τ)^2= -Complex.I/(2*(A:ℂ)^2*(N:ℂ)^2*(τ:ℂ)) := by
  unfold normalizedSFactor
  rw [mul_pow,mul_pow,odd_factor_inverted_square]
  have hv : (((inverted τ).im^(3/2:ℝ)/τ.im^(3/2:ℝ))^2)=
      (Complex.normSq (τ:ℂ))⁻¹^3 := by
    rw [div_pow,height_three_half_square _ (inverted τ).im_pos,height_three_half_square _ τ.im_pos,
      ←div_pow,inverted_height_ratio]
  have hv' : ((((inverted τ).im^(3/2:ℝ):ℝ):ℂ)/((τ.im^(3/2:ℝ):ℝ):ℂ))^2=
      ((Complex.normSq (τ:ℂ):ℂ)⁻¹)^3 := by exact_mod_cast hv
  rw [hv',Complex.normSq_eq_conj_mul_self]
  have ht := τ.ne_zero
  have hb : star (τ:ℂ)≠0 := by simpa using ht
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℂ)≠0 := by exact_mod_cast NeZero.ne A
  simp only [Complex.star_def] at hb ⊢
  field_simp

lemma norm_normalizedSFactor_sq (A N : ℕ) [NeZero A] [NeZero N] (τ : ℍ) :
    ‖normalizedSFactor A N τ‖^2=1/(2*(A:ℝ)^2*(N:ℝ)^2*‖(τ:ℂ)‖) := by
  have h := congrArg norm (normalizedSFactor_square A N τ)
  simpa only [norm_pow,norm_div,norm_neg,Complex.norm_I,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat] using h

/-- Literal sum of squared norms of all genuine odd theta components. -/
def componentMass (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) : ℝ :=
  ∑r : Residues A N,‖normalized A N r z τ‖^2

lemma componentMass_S (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) :
    componentMass A N z (inverted τ)=componentMass A N z τ/‖(τ:ℂ)‖ := by
  unfold componentMass
  simp_rw [normalized_S,norm_mul,mul_pow]
  rw [←Finset.mul_sum,norm_normalizedSFactor_sq]
  change 1/(2*(A:ℝ)^2*(N:ℝ)^2*‖(τ:ℂ)‖)*(∑r : Residues A N,
    ‖transform A N (fun s=>normalized A N s z τ) r‖^2)=_
  rw [transform_norm_sq]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℝ)≠0 := by exact_mod_cast NeZero.ne A
  field_simp

lemma componentMass_T (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) :
    componentMass A N z (TernaryThetaCosetTranslation.translate τ)=componentMass A N z τ := by
  unfold componentMass
  apply Finset.sum_congr rfl
  intro r _
  rw [TernaryThetaRectangularVectorTranslation.normalized_translate,norm_mul]
  have h : ‖TernaryThetaRectangularVectorTranslation.tPhase A N r‖=1 := by
    simp [TernaryThetaRectangularVectorTranslation.tPhase,TernaryThetaCosetTranslation.e,Complex.norm_exp]
  rw [h,one_mul]

lemma sqrt_inverted_height (τ : ℍ) :
    Real.sqrt (inverted τ).im=Real.sqrt τ.im/‖(τ:ℂ)‖ := by
  have ht : 0<‖(τ:ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  have hs : 0≤Real.sqrt τ.im/‖(τ:ℂ)‖ := div_nonneg (Real.sqrt_nonneg _) ht.le
  apply (Real.sqrt_eq_iff_eq_sq (inverted τ).im_pos.le hs).mpr
  rw [div_pow,Real.sq_sqrt τ.im_pos.le,←Complex.normSq_eq_norm_sq]
  have h := inverted_height_ratio τ
  have hv := τ.im_pos.ne'
  field_simp at h ⊢
  nlinarith

/-- Actual weight -1/2 Petersson mass; convergence of its global integral is a separate obligation. -/
def peterssonMass (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) : ℝ :=
  componentMass A N z τ/Real.sqrt τ.im

lemma peterssonMass_S (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) :
    peterssonMass A N z (inverted τ)=peterssonMass A N z τ := by
  rw [peterssonMass,componentMass_S,sqrt_inverted_height,peterssonMass]
  have ht : ‖(τ:ℂ)‖≠0 := norm_ne_zero_iff.mpr τ.ne_zero
  field_simp

lemma peterssonMass_T (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) :
    peterssonMass A N z (TernaryThetaCosetTranslation.translate τ)=peterssonMass A N z τ := by
  rw [peterssonMass,componentMass_T,TernaryThetaCosetTranslation.translate_im,peterssonMass]

lemma peterssonMass_nonneg (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) : 0≤peterssonMass A N z τ := by
  exact div_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Real.sqrt_nonneg _)

end DirichletWeylBound.TernaryThetaRectangularVectorMass
