module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryTaylor
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryMoments
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped FourierTransform
namespace DirichletWeylBound.TripleStationarySeries
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap TripleStationaryOperator
open TriplePhaseStationaryRemainder TripleStationaryMoments

def phaseParameter (s X : ℝ) (ξ : Vector) : ℝ := -Real.pi/(2*X)*quadratic s ξ

lemma coefficient_mul {X : ℝ} (hX : 0<X) (s : ℝ) (j : ℕ) (ξ : Vector) :
    coefficient X j*((-4*(Real.pi : ℂ)^2)*(quadratic s ξ : ℂ))^j=
      (I*(phaseParameter s X ξ : ℂ))^j/(j.factorial : ℂ) := by
  have he : I/(8*(Real.pi : ℂ)*(X : ℂ))*((-4*(Real.pi : ℂ)^2)*(quadratic s ξ : ℂ))=
      I*(phaseParameter s X ξ : ℂ) := by
    unfold phaseParameter
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr hX.ne']
    ring
  unfold coefficient
  rw [div_mul_eq_mul_div,← mul_pow,he]

/-- Each expansion coefficient is the actual signed quadratic differential operator at zero. -/
lemma fourier_expansion (N : ℕ) (s : ℝ) {X : ℝ} (hX : 0<X) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    (𝓕 (expansion N s X H) : SchwartzMap Vector ℂ) ξ=
      (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (phaseParameter s X ξ) := by
  simp only [expansion,FourierTransform.fourier_sum,FourierTransform.fourier_smul,sum_apply,smul_apply,smul_eq_mul]
  unfold TripleStationaryTaylor.polynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [fourier_iterate,← mul_assoc,coefficient_mul hX]
  ring

lemma integrable_fourier_polynomial (N : ℕ) (s : ℝ) {X : ℝ} (hX : 0<X) (H : SchwartzMap Vector ℂ) :
    Integrable (fun ξ : Vector => (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (phaseParameter s X ξ)) := by
  have he : (fun ξ : Vector => (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (phaseParameter s X ξ))=
      (𝓕 (expansion N s X H) : SchwartzMap Vector ℂ) := funext (fun ξ => (fourier_expansion N s hX H ξ).symm)
  rw [he]
  exact (𝓕 (expansion N s X H)).integrable

lemma integral_polynomial (N : ℕ) (s : ℝ) {X : ℝ} (hX : 0<X) (H : SchwartzMap Vector ℂ) :
    (∫ ξ : Vector, (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (phaseParameter s X ξ))=expansion N s X H 0 := by
  rw [← integral_fourier (expansion N s X H)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => (fourier_expansion N s hX H ξ).symm)

lemma dualPhase_eq (s : ℝ) {X : ℝ} (hX : 0<X) (ξ : Vector) :
    dualPhase s (4*Real.pi*X) ξ=Complex.exp (I*(phaseParameter s X ξ : ℂ)) := by
  have he : -2*Real.pi^2/(4*Real.pi*X)*quadratic s ξ= -Real.pi/(2*X)*quadratic s ξ := by
    field_simp [Real.pi_ne_zero,hX.ne']
    ring
  simp only [dualPhase,phaseParameter,he]

lemma norm_multiplier_remainder (N : ℕ) {s X : ℝ} (hs : s^2=1) (hX : 0<X) (ξ : Vector) :
    ‖dualPhase s (4*Real.pi*X) ξ-TripleStationaryTaylor.polynomial N (phaseParameter s X ξ)‖≤
      (Real.pi/(2*X))^N*‖ξ‖^(2*N) := by
  rw [dualPhase_eq s hX]
  apply (TripleStationaryTaylor.norm_remainder N _).trans
  have he : |phaseParameter s X ξ|≤(Real.pi/(2*X))*‖ξ‖^2 := by
    unfold phaseParameter
    rw [abs_mul,abs_div,abs_neg,abs_of_pos Real.pi_pos,abs_of_pos (mul_pos (by norm_num) hX)]
    exact mul_le_mul_of_nonneg_left (abs_quadratic_le hs ξ) (by positivity)
  calc
    _ ≤ ((Real.pi/(2*X))*‖ξ‖^2)^N := pow_le_pow_left₀ (abs_nonneg _) he N
    _ = _ := by rw [mul_pow,← pow_mul]

lemma dual_remainder (N : ℕ) {s X : ℝ} (hs : s^2=1) (hX : 0<X) (H : SchwartzMap Vector ℂ) :
    ‖(∫ ξ : Vector, (𝓕 H) ξ*dualPhase s (4*Real.pi*X) ξ)-expansion N s X H 0‖≤
      (Real.pi/(2*X))^N*moment H (2*N) := by
  rw [← integral_polynomial N s hX H,← integral_sub (integrable_dualPhase H s _) (integrable_fourier_polynomial N s hX H)]
  apply (norm_integral_le_integral_norm _).trans
  rw [moment,← integral_const_mul]
  apply integral_mono
  · exact ((integrable_dualPhase H s _).sub (integrable_fourier_polynomial N s hX H)).norm
  · exact (integrable_moment H (2*N)).const_mul _
  · intro ξ
    dsimp only
    rw [← mul_sub,norm_mul]
    calc
      _ ≤ ‖(𝓕 H) ξ‖*((Real.pi/(2*X))^N*‖ξ‖^(2*N)) :=
        mul_le_mul_of_nonneg_left (norm_multiplier_remainder N hs hX ξ) (norm_nonneg _)
      _ = _ := by ring

/-- Arbitrary finite-order stationary expansion from the actual Gaussian Fourier identity. -/
theorem stationary_remainder (N : ℕ) {s X : ℝ} (hs : s^2=1) (hX : 0<X) (H : SchwartzMap Vector ℂ) :
    ‖(∫ u : Vector, H u*Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)))-
      (((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*expansion N s X H 0‖≤
      (2*X)^(-3/2 : ℝ)*(Real.pi/(2*X))^N*moment H (2*N) := by
  have hid := TriplePhaseStationaryQuadratic.stationary_identity H hs (show 0<4*Real.pi*X by positivity)
  have hphase (u : Vector) : Complex.exp (I*((4*Real.pi*X*quadratic s u/2 : ℝ) : ℂ))=
      Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)) := by congr 1;push_cast;ring
  have hc : (Real.sqrt (2*Real.pi/(4*Real.pi*X)) : ℂ)^3=(((2*X)^(-3/2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast TriplePhaseStationaryNormalization.gaussian_coefficient hX
  simp_rw [hphase] at hid
  rw [hc] at hid
  change (∫ u : Vector, H u*Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)))=
    (((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*(∫ ξ : Vector, (𝓕 H) ξ*dualPhase s (4*Real.pi*X) ξ) at hid
  have hcoef : 0≤(2*X)^(-3/2 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [hid,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef]
  have he : -I*(s : ℂ)*Real.pi/4=I*((-s*Real.pi/4 : ℝ) : ℂ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal,mul_one]
  exact (mul_le_mul_of_nonneg_left (dual_remainder N hs hX H) hcoef).trans_eq (by ring)

end DirichletWeylBound.TripleStationarySeries
