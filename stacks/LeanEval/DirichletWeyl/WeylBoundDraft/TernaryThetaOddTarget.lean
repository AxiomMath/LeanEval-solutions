module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFiniteFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddTarget
open UpperHalfPlane MeasureTheory TernaryThetaOddPoisson TernaryThetaOddFiniteFourier
open TernaryThetaOddFinite TernaryThetaOddSchwartz TernaryThetaFourierInversion
open TernaryThetaEuclidean TernaryThetaOddLattice
open scoped FourierTransform

lemma factor_ne_zero (τ : ℍ) : factor τ≠0 := by
  apply mul_ne_zero (by norm_num : (2:ℂ)≠0)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Complex.cpow_ne_zero_iff.mpr
  exact Or.inl (div_ne_zero (by exact_mod_cast Real.pi_pos.ne') (coefficient_ne_zero τ i))

lemma odd_factor_ne_zero (τ : ℍ) : factor τ/star (τ:ℂ)≠0 := by
  exact div_ne_zero (factor_ne_zero τ) (by simpa using τ.ne_zero)

lemma summable_dual_test (N : ℕ) [NeZero N] (z τ : ℍ) :
    Summable (fun m : Fin 3 → ℤ => test z τ (dualpoint N m)) := by
  have h := (dualIntegerEquiv N).summable_iff.mpr
    (MultidimensionalPoisson.summable_dual_fourier (TernaryThetaOddLattice.lattice N)
      (euclideanTest z (inverted τ)))
  simp only [Function.comp_def] at h
  simp_rw [dualIntegerEquiv_coe,dual_frequency,TernaryThetaOddEuclidean.fourier_inverted,
    inverted_involutive] at h
  exact (summable_mul_left_iff (odd_factor_ne_zero (inverted τ))).mp h

lemma summable_dual_weighted (N : ℕ) [NeZero N] (z τ : ℍ) :
    Summable (fun m : Fin 3 → ℤ => (sign (m 0:ZMod 3):ℂ)*test z τ (dualpoint N m)) := by
  apply Summable.of_norm
  apply (summable_dual_test N z τ).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  rw [norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (sign_bound _)

/-- Genuine dual eta series, with its fractional coordinates fixed by the auxiliary lattice. -/
def dualRaw (N : ℕ) (z τ : ℍ) : ℂ :=
  ∑'m : Fin 3 → ℤ,(sign (m 0:ZMod 3):ℂ)*test z τ (dualpoint N m)

lemma raw_poisson_evaluated (N : ℕ) [NeZero N] (z τ : ℍ) :
    raw N z τ=(Complex.I*(Real.sqrt 3:ℂ)/(3*(N:ℂ)))*(factor τ/star (τ:ℂ))*dualRaw N z (inverted τ) := by
  rw [TernaryThetaOddPoisson.raw_poisson]
  simp_rw [finiteFactor_evaluation]
  have he : (∑'m : Fin 3 → ℤ,test z (inverted τ) (dualpoint N m)*
      (Complex.I*(Real.sqrt 3:ℂ)*(sign (m 0:ZMod 3):ℂ)))=
      (Complex.I*(Real.sqrt 3:ℂ))*dualRaw N z (inverted τ) := by
    rw [dualRaw,←tsum_mul_left]
    apply tsum_congr
    intro m
    ring
  rw [he]
  ring

lemma raw_S (N : ℕ) [NeZero N] (z τ : ℍ) :
    raw N z (inverted τ)=(Complex.I*(Real.sqrt 3:ℂ)/(3*(N:ℂ)))*
      (factor (inverted τ)/star ((inverted τ):ℂ))*dualRaw N z τ := by
  simpa only [inverted_involutive] using raw_poisson_evaluated N z (inverted τ)

/-- Height normalization is kept explicit while the target weight is identified. -/
def heightNormalized (a : ℝ) (N : ℕ) (z τ : ℍ) : ℂ := (τ.im^a:ℝ)*raw N z τ

def dualHeightNormalized (a : ℝ) (N : ℕ) (z τ : ℍ) : ℂ := (τ.im^a:ℝ)*dualRaw N z τ

def sFactor (a : ℝ) (N : ℕ) (τ : ℍ) : ℂ :=
  (((inverted τ).im^a:ℝ)/(τ.im^a:ℝ):ℂ)*(Complex.I*(Real.sqrt 3:ℂ)/(3*(N:ℂ)))*
    (factor (inverted τ)/star ((inverted τ):ℂ))

/-- Exact S law for every explicitly chosen height normalization, with no assumed weight convention. -/
lemma heightNormalized_S (a : ℝ) (N : ℕ) [NeZero N] (z τ : ℍ) :
    heightNormalized a N z (inverted τ)=sFactor a N τ*dualHeightNormalized a N z τ := by
  have hv : (τ.im^a:ℝ)≠0 := (Real.rpow_pos_of_pos τ.im_pos a).ne'
  have hv' : ((τ.im^a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hv
  rw [heightNormalized,raw_S,sFactor,dualHeightNormalized]
  field_simp

lemma heightNormalized_one (N : ℕ) (z τ : ℍ) : heightNormalized 1 N z τ=normalized N z τ := by
  simp only [heightNormalized,Real.rpow_one,normalized]

lemma heightNormalized_T (a : ℝ) (N : ℕ) (z τ : ℍ) :
    heightNormalized a N z (TernaryThetaCosetTranslation.translate τ)=heightNormalized a N z τ := by
  simp only [heightNormalized,TernaryThetaCosetTranslation.translate_im,TernaryThetaOddTranslation.raw_translate]

end DirichletWeylBound.TernaryThetaOddTarget
