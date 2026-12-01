module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestPacketCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestSchwartzPacket
open Complex Set LowTestSquareRootPacket
open scoped SchwartzMap

/-- The actual even weighted whole-line spectral packet. -/
def weighted (T : ℝ) (z : ℂ) : ℂ := packet T z*z*Complex.sinh (Real.pi*z)
lemma weighted_even (T : ℝ) (z : ℂ) : weighted T (-z)=weighted T z := by
  simp only [weighted,even,mul_neg,Complex.sinh_neg,neg_mul,neg_neg]
lemma weighted_zero (T : ℝ) : weighted T 0=0 := by simp [weighted]
lemma analytic (T : ℝ) {z : ℂ} (hz : |z.im|<1) : AnalyticAt ℂ (weighted T) z := by
  have hzu : z∈LowTestGammaProduct.strip := by change |z.im|<3/2; linarith
  exact ((analyticAt T hzu).mul analyticAt_id).mul (by fun_prop)

lemma norm_sinh_le (z : ℂ) : ‖Complex.sinh z‖≤Real.exp |z.re| := by
  rw [Complex.sinh,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hn := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at hn
  have h1 := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs z.re)
  linarith
lemma norm_le_height {z : ℂ} (hz : |z.im|≤1) : ‖z‖≤1+|z.re| := by
  have h := norm_add_le (z.re:ℂ) ((z.im:ℂ)*I)
  rw [Complex.re_add_im] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at h
  linarith

/-- Every polynomial weight is absorbed by the actual shifted Gaussian bound. -/
lemma weighted_strip_bound {T : ℝ} (hT : 0<T) (N : ℕ) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤1→(1+|z.re|)^N*‖weighted T z‖≤A := by
  obtain ⟨B,hB,hBound⟩ := shifted_gaussian (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3/2)
  obtain ⟨C,hC,hGauss⟩ := StripGaussianSchwartz.weighted_gaussian_bound
    (by positivity : 0<(1:ℝ)/(2*T^2)) Real.pi (N+1)
  refine ⟨(B/T*Real.exp (1/(2*T^2)))*C,by positivity,?_⟩
  intro z hz
  have hs : ‖Complex.sinh (Real.pi*z)‖≤Real.exp (Real.pi*|z.re|) := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_pos Real.pi_pos] using
      norm_sinh_le ((Real.pi:ℂ)*z)
  have hp := hBound T hT z hz
  norm_num only [one_pow] at hp
  calc
    _ = (1+|z.re|)^N*(‖packet T z‖*‖z‖*‖Complex.sinh (Real.pi*z)‖) := by rw [weighted,norm_mul,norm_mul]
    _ ≤ (1+|z.re|)^N*((B/T*Real.exp ((1-z.re^2)/(2*T^2)))*(1+|z.re|)*Real.exp (Real.pi*|z.re|)) := by
      gcongr
      exact norm_le_height hz
    _ = (B/T*Real.exp (1/(2*T^2)))*
        ((1+|z.re|)^(N+1)*Real.exp (-(1/(2*T^2))*z.re^2+Real.pi*|z.re|)) := by
      rw [pow_succ (1+|z.re|) N,show (1-z.re^2)/(2*T^2)=1/(2*T^2)-(1/(2*T^2))*z.re^2 by ring,
        Real.exp_sub,Real.exp_add,neg_mul,Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hGauss z.re) (by positivity)

/-- The genuine noncompact even low-test packet with its original KL weight is Schwartz. -/
def weightedProfile (T : ℝ) (hT : 0<T) : 𝓢(ℝ,ℂ) :=
  StripGaussianSchwartz.of_weighted_strip (weighted T) (fun _ => analytic T) (weighted_strip_bound hT)
lemma weightedProfile_apply (T : ℝ) (hT : 0<T) (t : ℝ) :
    weightedProfile T hT t=packet T (t:ℂ)*(t*Real.sinh (Real.pi*t):ℝ) := by
  change weighted T (t:ℂ)=_
  simp only [weighted,ofReal_mul,Complex.ofReal_sinh]
  ring
lemma weightedProfile_even (T : ℝ) (hT : 0<T) (t : ℝ) : weightedProfile T hT (-t)=weightedProfile T hT t := by
  change weighted T ((-t:ℝ):ℂ)=weighted T (t:ℂ)
  rw [ofReal_neg,weighted_even]
lemma weightedProfile_zero (T : ℝ) (hT : 0<T) : weightedProfile T hT 0=0 := by
  change weighted T ((0:ℝ):ℂ)=0
  rw [ofReal_zero,weighted_zero]

end DirichletWeylBound.LowTestSchwartzPacket
