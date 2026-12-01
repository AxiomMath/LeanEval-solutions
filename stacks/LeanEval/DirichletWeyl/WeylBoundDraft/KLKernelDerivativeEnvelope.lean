module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselMinusSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLKernelDerivativeEnvelope
open Complex BesselMinusSmooth BesselKOrderDecay

lemma sqrt_bound {t x : ℝ} (ht : 0≤t) (hx : 0<x) :
    Real.sqrt (Real.pi/(x*Real.cos (shiftAngle t))) ≤
      Real.sqrt (2*Real.pi)*x^(-(1/2:ℝ))*(1+t) := by
  have hc : 1/(2*(1+t))≤Real.cos (shiftAngle t) := by
    simpa only [abs_of_nonneg ht] using cos_shiftAngle_lower t
  have hden : x/(2*(1+t))≤x*Real.cos (shiftAngle t) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc hx.le
  have hpow : (1+t)^(1/2:ℝ)≤1+t := by
    calc
      _ ≤ (1+t)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  calc
    _ ≤ Real.sqrt (Real.pi/(x/(2*(1+t)))) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden)
    _ = Real.sqrt (2*Real.pi)*x^(-(1/2:ℝ))*(1+t)^(1/2:ℝ) := by
      rw [show Real.pi/(x/(2*(1+t)))=(2*Real.pi)*(1+t)/x by field_simp,
        Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_neg hx.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

lemma nonnegative_order {t x : ℝ} (ht : 0≤t) (hx : 0<x) (k : ℕ) :
    x^k*‖iteratedDeriv k (BesselK.K (I*(t:ℂ))) x‖ ≤
      (Real.exp 1*(k.factorial:ℝ)*4^k*Real.sqrt (2*Real.pi))*
        x^(-(1/2:ℝ))*(1+t)^(k+1)*Real.exp (-Real.pi*t/2) := by
  let θ := shiftAngle t
  have hθ := shiftAngle_bounds t
  have hc : 0<Real.cos θ := cos_pos hθ.1 hθ.2
  have hcl : 1/(2*(1+t))≤Real.cos θ := by
    simpa only [abs_of_nonneg ht] using cos_shiftAngle_lower t
  have hpow : 2/(x*Real.cos θ)≤(4/x)*(1+t) := by
    have hY : x/(2*(1+t))≤x*Real.cos θ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hcl hx.le
    calc
      _ ≤ 2/(x/(2*(1+t))) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hY
      _ = _ := by field_simp;ring
  have hz : zeroOrder (x*Real.cos θ/2)≤Real.sqrt (2*Real.pi)*x^(-(1/2:ℝ))*(1+t) := by
    have h := zeroOrder_le_sqrt (by positivity : 0<x*Real.cos θ/2)
    rw [show 2*(x*Real.cos θ/2)=x*Real.cos θ by ring] at h
    exact h.trans (sqrt_bound ht hx)
  have hz0 := zeroOrder_nonneg (x*Real.cos θ/2)
  have he : Real.exp (-θ*t)≤Real.exp 1*Real.exp (-Real.pi*t/2) := by
    simpa only [abs_of_nonneg ht] using exp_shiftAngle_le t
  rw [iteratedDeriv_K_eq_shiftJet ht hθ.1 hθ.2 k hx]
  calc
    _ ≤ x^k*(Real.exp (-θ*t)*((k.factorial:ℝ)*(2/(x*Real.cos θ))^k)*zeroOrder (x*Real.cos θ/2)) :=
      mul_le_mul_of_nonneg_left (norm_shiftJet_le t k hx le_rfl hc) (by positivity)
    _ ≤ x^k*((Real.exp 1*Real.exp (-Real.pi*t/2))*
        ((k.factorial:ℝ)*((4/x)*(1+t))^k)*(Real.sqrt (2*Real.pi)*x^(-(1/2:ℝ))*(1+t))) := by
      gcongr
    _ = _ := by
      rw [mul_pow,div_pow,pow_succ]
      field_simp

lemma bound (t : ℝ) {x : ℝ} (hx : 0<x) (k : ℕ) :
    x^k*‖iteratedDeriv k (BesselK.K (I*(t:ℂ))) x‖ ≤
      (Real.exp 1*(k.factorial:ℝ)*4^k*Real.sqrt (2*Real.pi))*
        x^(-(1/2:ℝ))*(1+|t|)^(k+1)*Real.exp (-Real.pi*|t|/2) := by
  rcases le_total 0 t with ht|ht
  · simpa only [abs_of_nonneg ht] using nonnegative_order ht hx k
  · have he : BesselK.K (I*((-t:ℝ):ℂ))=BesselK.K (I*(t:ℂ)) := by
      funext y
      rw [show I*((-t:ℝ):ℂ)=-(I*(t:ℂ)) by push_cast;ring,BesselK.K_neg_order]
    have h := nonnegative_order (neg_nonneg.mpr ht) hx k
    simpa only [he,abs_of_nonpos ht] using h

end DirichletWeylBound.KLKernelDerivativeEnvelope
