module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorMass
open UpperHalfPlane TernaryThetaFourierInversion TernaryThetaOddDiscriminant
open TernaryThetaOddVectorKernel TernaryThetaOddVectorPoisson TernaryThetaOddVectorIsometry
open TernaryThetaOddWeight

lemma normalizedSFactor_square (N : ℕ) [NeZero N] (τ : ℍ) :
    (normalizedSFactor N τ)^2= -Complex.I/(18*(N:ℂ)^2*(τ:ℂ)) := by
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
  simp only [Complex.star_def] at hb ⊢
  field_simp
  norm_num

lemma norm_normalizedSFactor_sq (N : ℕ) [NeZero N] (τ : ℍ) :
    ‖normalizedSFactor N τ‖^2=1/(18*(N:ℝ)^2*‖(τ:ℂ)‖) := by
  have h := congrArg norm (normalizedSFactor_square N τ)
  simpa only [norm_pow,norm_div,norm_neg,Complex.norm_I,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat] using h

/-- Literal sum of squared norms of all genuine odd theta components. -/
def componentMass (N : ℕ) [NeZero N] (z τ : ℍ) : ℝ :=
  ∑r : Residues N,‖normalized N r z τ‖^2

lemma componentMass_S (N : ℕ) [NeZero N] (z τ : ℍ) :
    componentMass N z (inverted τ)=componentMass N z τ/‖(τ:ℂ)‖ := by
  unfold componentMass
  simp_rw [normalized_S,norm_mul,mul_pow]
  rw [←Finset.mul_sum,norm_normalizedSFactor_sq]
  change 1/(18*(N:ℝ)^2*‖(τ:ℂ)‖)*(∑r : Residues N,
    ‖transform N (fun s=>normalized N s z τ) r‖^2)=_
  rw [transform_norm_sq]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

lemma componentMass_T (N : ℕ) [NeZero N] (z τ : ℍ) :
    componentMass N z (TernaryThetaCosetTranslation.translate τ)=componentMass N z τ := by
  unfold componentMass
  apply Finset.sum_congr rfl
  intro r _
  rw [TernaryThetaOddVectorTranslation.normalized_translate,norm_mul]
  have h : ‖TernaryThetaOddVectorTranslation.tPhase N r‖=1 := by
    simp [TernaryThetaOddVectorTranslation.tPhase,TernaryThetaCosetTranslation.e,Complex.norm_exp]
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
def peterssonMass (N : ℕ) [NeZero N] (z τ : ℍ) : ℝ :=
  componentMass N z τ/Real.sqrt τ.im

lemma peterssonMass_S (N : ℕ) [NeZero N] (z τ : ℍ) :
    peterssonMass N z (inverted τ)=peterssonMass N z τ := by
  rw [peterssonMass,componentMass_S,sqrt_inverted_height,peterssonMass]
  have ht : ‖(τ:ℂ)‖≠0 := norm_ne_zero_iff.mpr τ.ne_zero
  field_simp

lemma peterssonMass_T (N : ℕ) [NeZero N] (z τ : ℍ) :
    peterssonMass N z (TernaryThetaCosetTranslation.translate τ)=peterssonMass N z τ := by
  rw [peterssonMass,componentMass_T,TernaryThetaCosetTranslation.translate_im,peterssonMass]

lemma peterssonMass_nonneg (N : ℕ) [NeZero N] (z τ : ℍ) : 0≤peterssonMass N z τ := by
  exact div_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Real.sqrt_nonneg _)

end DirichletWeylBound.TernaryThetaOddVectorMass
