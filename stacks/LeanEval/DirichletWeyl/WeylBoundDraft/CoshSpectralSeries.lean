module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped FourierTransform
namespace DirichletWeylBound.CoshSpectralSeries
open CoshStationaryPhase CoshSpectralOperator CoshSpectralMoments

lemma integrable_polynomial (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (-2*s*Real.pi^2*ξ^2/x)) := by
  have he : (fun ξ : ℝ => (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (-2*s*Real.pi^2*ξ^2/x))=
      (𝓕 (expansion N s x H) : SchwartzMap ℝ ℂ) := funext (fun ξ => (fourier_expansion N s x H ξ).symm)
  rw [he]
  exact (𝓕 (expansion N s x H)).integrable

lemma integral_polynomial (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) :
    (∫ ξ : ℝ, (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (-2*s*Real.pi^2*ξ^2/x))=
      expansion N s x H 0 := by
  rw [← integral_fourier (expansion N s x H)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => (fourier_expansion N s x H ξ).symm)

def dualRemainder (N : ℕ) (x : ℝ) (H : SchwartzMap ℝ ℂ) : ℂ :=
  ∫ ξ : ℝ, (𝓕 H) ξ*(dualPhase x ξ-TripleStationaryTaylor.polynomial N (-2*Real.pi^2*ξ^2/x))

lemma integrable_remainder (N : ℕ) (x : ℝ) (H : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => (𝓕 H) ξ*(dualPhase x ξ-TripleStationaryTaylor.polynomial N (-2*Real.pi^2*ξ^2/x))) := by
  simp_rw [mul_sub]
  convert (integrable_dualPhase H x).sub (integrable_polynomial N 1 x H) using 1
  funext ξ
  simp only [Pi.sub_apply,mul_one]

/-- Exact Fourier-side identity; the finite correction terms have not been discarded. -/
lemma dual_expansion (N : ℕ) (x : ℝ) (H : SchwartzMap ℝ ℂ) :
    (∫ ξ : ℝ, (𝓕 H) ξ*dualPhase x ξ)=expansion N 1 x H 0+dualRemainder N x H := by
  rw [dualRemainder]
  simp_rw [mul_sub]
  rw [integral_sub (integrable_dualPhase H x) (by simpa only [mul_one] using integrable_polynomial N 1 x H)]
  have hp := integral_polynomial N 1 x H
  simp only [mul_one] at hp
  rw [hp]
  ring

lemma norm_multiplier_remainder (N : ℕ) {x : ℝ} (hx : 0<x) (ξ : ℝ) :
    ‖dualPhase x ξ-TripleStationaryTaylor.polynomial N (-2*Real.pi^2*ξ^2/x)‖≤
      (2*Real.pi^2/x)^N*‖ξ‖^(2*N) := by
  apply (TripleStationaryTaylor.norm_remainder N _).trans_eq
  have he : |-2*Real.pi^2*ξ^2/x|=(2*Real.pi^2/x)*‖ξ‖^2 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg (sq_nonneg Real.pi),
      abs_of_nonneg (sq_nonneg ξ),Real.norm_eq_abs,sq_abs]
    norm_num
    ring
  rw [he,mul_pow,← pow_mul]

/-- Arbitrary-order scalar remainder with its genuine Fourier moment. -/
theorem dual_remainder_bound (N : ℕ) {x : ℝ} (hx : 0<x) (H : SchwartzMap ℝ ℂ) :
    ‖dualRemainder N x H‖≤(2*Real.pi^2/x)^N*moment H (2*N) := by
  apply (norm_integral_le_integral_norm _).trans
  rw [moment,← integral_const_mul]
  apply integral_mono
  · exact (integrable_remainder N x H).norm
  · exact (integrable_moment H (2*N)).const_mul _
  · intro ξ
    dsimp only
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_multiplier_remainder N hx ξ) (norm_nonneg _)).trans_eq (by ring)

/-- Exact finite stationary expansion and explicit remainder of the original quadratic integral. -/
theorem stationary_expansion (N : ℕ) {x : ℝ} (hx : 0<x) (H : SchwartzMap ℝ ℂ) :
    (∫ u : ℝ, H u*Complex.exp (I*x*u^2/2))=
      (Real.sqrt (2*Real.pi/x) : ℂ)*Complex.exp (I*Real.pi/4)*
        (expansion N 1 x H 0+dualRemainder N x H) := by
  rw [stationary_phase H hx]
  simp_rw [← dualPhase_eq]
  rw [dual_expansion]

lemma coefficient_factor (N : ℕ) {x : ℝ} (hx : 0<x) :
    Real.sqrt (2*Real.pi/x)*(2*Real.pi^2/x)^N=
      (Real.sqrt (2*Real.pi)*(2*Real.pi^2)^N)*x^(-1/2-(N : ℝ)) := by
  rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow x,div_pow,div_mul_div_comm]
  have he : x^(1/2 : ℝ)*x^N=x^(1/2+(N : ℝ)) := by
    rw [← Real.rpow_natCast x N,← Real.rpow_add hx]
  rw [he,div_eq_mul_inv,← Real.rpow_neg hx.le]
  congr 2
  ring

/-- Quantitative arbitrary-order scalar expansion using finite actual derivative masses. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (H : SchwartzMap ℝ ℂ) (B : ℝ), 0≤B →
      (∀ i≤2*N+2, CoshLocalizedBounds.derivativeMass H i≤B) →
    ∀ x : ℝ, 0<x →
      ‖(∫ u : ℝ, H u*Complex.exp (I*x*u^2/2))-
        (Real.sqrt (2*Real.pi/x) : ℂ)*Complex.exp (I*Real.pi/4)*expansion N 1 x H 0‖≤
        C*B*x^(-1/2-(N : ℝ)) := by
  obtain ⟨D,hD,hDb⟩ := exists_moment_bound (2*N)
  let A := Real.sqrt (2*Real.pi)*(2*Real.pi^2)^N
  refine ⟨A*D,by dsimp [A];positivity,?_⟩
  intro H B hB hb x hx
  rw [stationary_expansion N hx H,mul_add,add_sub_cancel_left,norm_mul,norm_mul]
  have he : I*(Real.pi : ℂ)/4=I*((Real.pi/4 : ℝ) : ℂ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2*Real.pi/x)*((2*Real.pi^2/x)^N*moment H (2*N)) :=
      mul_le_mul_of_nonneg_left (dual_remainder_bound N hx H) (Real.sqrt_nonneg _)
    _ = A*x^(-1/2-(N : ℝ))*moment H (2*N) := by rw [← mul_assoc,coefficient_factor N hx]
    _ ≤ A*x^(-1/2-(N : ℝ))*(D*B) := mul_le_mul_of_nonneg_left (hDb H B hB hb) (by dsimp [A];positivity)
    _ = _ := by ring

end DirichletWeylBound.CoshSpectralSeries
