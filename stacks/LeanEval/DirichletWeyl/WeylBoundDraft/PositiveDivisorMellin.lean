module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalGaussianMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveDivisorPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveDivisorMellin
open Complex MeasureTheory Set

/-- Exact positive-height Mellin density for a nonzero signed-divisor theta mode. -/
def density (s : ℂ) (Q Y C N t : ℝ) : ℂ :=
  (t:ℂ)^(s-1)*((t/Q/Y:ℝ):ℂ)^(-(1/2:ℂ))*
    Complex.exp (((-(Real.pi*Y*C^2/Q)*t):ℝ):ℂ)*
      Complex.exp (((-(Real.pi*Y*N^2*Q/C^2)/t):ℝ):ℂ)

lemma density_eq (s : ℂ) {Q Y C N t : ℝ} (hQ : 0<Q) (hY : 0<Y)
    (hC : 0<C) (ht : 0<t) :
    density s Q Y C N t=((Q*Y:ℝ):ℂ)^(1/2:ℂ)*
      ReciprocalGaussianMellin.kernel (s-1/2) (Real.pi*Y*C^2/Q) (N*Q/C^2) t := by
  rw [density,PositiveDivisorPowers.theta_weight s hQ hY ht,ReciprocalGaussianMellin.kernel]
  have hqC : (Q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hcC : (C:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have he : (((-(Real.pi*Y*C^2/Q)*t):ℝ):ℂ)+(((-(Real.pi*Y*N^2*Q/C^2)/t):ℝ):ℂ)=
      -((Real.pi*Y*C^2/Q:ℝ):ℂ)*t-((Real.pi*Y*C^2/Q:ℝ):ℂ)*((N*Q/C^2:ℝ):ℂ)^2/t := by
    push_cast
    field_simp
    ring
  calc
    _=((Q*Y:ℝ):ℂ)^(1/2:ℂ)*(t:ℂ)^((s-1/2)-1)*
      (Complex.exp (((-(Real.pi*Y*C^2/Q)*t):ℝ):ℂ)*Complex.exp (((-(Real.pi*Y*N^2*Q/C^2)/t):ℝ):ℂ)) := by ring
    _=_ := by rw [←Complex.exp_add,he];ring

lemma integrable_density {s : ℂ} (hs : 1/2<s.re) {Q Y C N : ℝ}
    (hQ : 0<Q) (hY : 0<Y) (hC : 0<C) :
    IntegrableOn (density s Q Y C N) (Ioi 0) := by
  have hν : 0<(s-(1/2:ℂ)).re := by norm_num;linarith
  apply ((ReciprocalGaussianMellin.integrable_kernel hν
    (div_pos (mul_pos (mul_pos Real.pi_pos hY) (sq_pos_of_pos hC)) hQ) (N*Q/C^2)).const_mul
      (((Q*Y:ℝ):ℂ)^(1/2:ℂ))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (density_eq s hQ hY hC ht).symm

/-- Exact conductor, height, and signed-divisor normalization of the genuine K integral. -/
lemma integral_density (s : ℂ) {Q Y C N : ℝ} (hQ : 0<Q) (hY : 0<Y)
    (hC : 0<C) (hN : 0<N) :
    (∫t : ℝ in Ioi 0,density s Q Y C N t)=
      2*(Q:ℂ)^s*(Real.sqrt Y:ℂ)*(N:ℂ)^(s-1/2)*(C:ℂ)^(1-2*s)*
        BesselK.K (s-1/2) (2*Real.pi*N*Y) := by
  have he : 2*(Real.pi*Y*C^2/Q)*(N*Q/C^2)=2*Real.pi*N*Y := by
    field_simp
  calc
    _=((Q*Y:ℝ):ℂ)^(1/2:ℂ)*
        (∫t : ℝ in Ioi 0,ReciprocalGaussianMellin.kernel (s-1/2) (Real.pi*Y*C^2/Q) (N*Q/C^2) t) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht=>density_eq s hQ hY hC ht
    _=_ := by
      rw [ReciprocalGaussianMellin.integral_kernel _ (by positivity) (by positivity),he]
      have hp := PositiveDivisorPowers.divisor_factor s hQ hY hC hN
      linear_combination 2*BesselK.K (s-1/2) (2*Real.pi*N*Y)*hp

end DirichletWeylBound.PositiveDivisorMellin
