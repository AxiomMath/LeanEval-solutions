module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSchwartzPacket

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestWeightedStrip
open Complex Set LowTestSquareRootPacket LowTestSchwartzPacket

lemma analytic (T : ℝ) {z : ℂ} (hz : |z.im|<3/2) : AnalyticAt ℂ (weighted T) z :=
  ((analyticAt T hz).mul analyticAt_id).mul (by fun_prop)

lemma norm_le_height {σ : ℝ} (hσ : 0≤σ) {z : ℂ} (hz : |z.im|≤σ) :
    ‖z‖≤(1+σ)*(1+|z.re|) := by
  have h := norm_add_le (z.re:ℂ) ((z.im:ℂ)*I)
  rw [Complex.re_add_im] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at h
  nlinarith [abs_nonneg z.re]

/-- Polynomial weighted bounds hold on every closed substrip of the genuine branch strip. -/
lemma weighted_bound {T σ : ℝ} (hT : 0<T) (hσ : 0≤σ) (hσlt : σ<3/2) (N : ℕ) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤σ→(1+|z.re|)^N*‖weighted T z‖≤A := by
  obtain ⟨B,hB,hBound⟩ := shifted_gaussian hσ hσlt
  obtain ⟨C,hC,hGauss⟩ := StripGaussianSchwartz.weighted_gaussian_bound
    (by positivity : 0<(1:ℝ)/(2*T^2)) Real.pi (N+1)
  refine ⟨(B/T*Real.exp (σ^2/(2*T^2)))*(1+σ)*C,by positivity,?_⟩
  intro z hz
  have hs : ‖Complex.sinh (Real.pi*z)‖≤Real.exp (Real.pi*|z.re|) := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_pos Real.pi_pos] using
      norm_sinh_le ((Real.pi:ℂ)*z)
  calc
    _ = (1+|z.re|)^N*(‖packet T z‖*‖z‖*‖Complex.sinh (Real.pi*z)‖) := by rw [weighted,norm_mul,norm_mul]
    _ ≤ (1+|z.re|)^N*((B/T*Real.exp ((σ^2-z.re^2)/(2*T^2)))*((1+σ)*(1+|z.re|))*Real.exp (Real.pi*|z.re|)) := by
      gcongr
      · exact hBound T hT z hz
      · exact norm_le_height hσ hz
    _ = ((B/T*Real.exp (σ^2/(2*T^2)))*(1+σ))*
        ((1+|z.re|)^(N+1)*Real.exp (-(1/(2*T^2))*z.re^2+Real.pi*|z.re|)) := by
      rw [pow_succ (1+|z.re|) N,show (σ^2-z.re^2)/(2*T^2)=σ^2/(2*T^2)-(1/(2*T^2))*z.re^2 by ring,
        Real.exp_sub,Real.exp_add,neg_mul,Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hGauss z.re) (by positivity)

lemma inverse_square_bound {T σ : ℝ} (hT : 0<T) (hσ : 0≤σ) (hσlt : σ<3/2) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤σ→‖weighted T z‖≤A/(1+|z.re|)^2 := by
  obtain ⟨A,hA,hb⟩ := weighted_bound hT hσ hσlt 2
  refine ⟨A,hA,fun z hz => (le_div_iff₀ (by positivity)).mpr ?_⟩
  simpa [mul_comm] using hb z hz

lemma weighted_I (T : ℝ) : weighted T I=0 := by
  simp [weighted,Complex.sinh_mul_I,Complex.sin_pi]
lemma weighted_neg_I (T : ℝ) : weighted T (-I)=0 := by rw [weighted_even,weighted_I]

end DirichletWeylBound.LowTestWeightedStrip
