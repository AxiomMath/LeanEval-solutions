module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCoshCancellation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshLaplacePowerBound
open Complex MeasureTheory Set SchwartzCoshCancellation
open scoped SchwartzMap

/-- The genuine two-term exponential remainder has a fractional-power bound. -/
lemma remainder_bound {z : ℝ} (hz : 0≤z) :
    ‖((Real.exp (-z)-1+z:ℝ):ℂ)‖≤z^(5/4:ℝ) := by
  by_cases hz1 : z≤1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=-(z:ℂ)) (by
      simpa [Complex.norm_real,abs_of_nonneg hz] using hz1)
    have he : Complex.exp (-(z:ℂ))-1-(-(z:ℂ))=((Real.exp (-z)-1+z:ℝ):ℂ) := by
      push_cast
      ring
    rw [he] at hh
    have hpow : z^2≤z^(5/4:ℝ) := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge' hz hz1 (by norm_num : (0:ℝ)≤5/4) (by norm_num : (5/4:ℝ)≤(2:ℕ))
    have hsq : ‖((Real.exp (-z)-1+z:ℝ):ℂ)‖≤z^2 := by simpa [Complex.norm_real,abs_of_nonneg hz] using hh
    exact hsq.trans hpow
  · have hlow := Real.add_one_le_exp (-z)
    have hup := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have hp : z≤z^(5/4:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz1) (by norm_num : (1:ℝ)≤5/4)
    exact (by linarith : Real.exp (-z)-1+z≤z).trans hp

lemma subtract_linear (c : ℝ) (g : 𝓢(ℝ,ℂ)) (hg : (∫v : ℝ,g v)=0)
    (hi : Integrable (fun v : ℝ => (Real.cosh (c*v):ℂ)*g v))
    (hcosh : (∫v : ℝ,(Real.cosh (c*v):ℂ)*g v)=0) {x : ℝ} (hx : 0≤x) :
    laplace c g x=∫v : ℝ,((Real.exp (-x*Real.cosh (c*v))-1+x*Real.cosh (c*v):ℝ):ℂ)*g v := by
  have he (v : ℝ) : ((Real.exp (-x*Real.cosh (c*v))-1+x*Real.cosh (c*v):ℝ):ℂ)*g v=
      (Real.exp (-x*Real.cosh (c*v)):ℂ)*g v-g v+(x:ℂ)*((Real.cosh (c*v):ℂ)*g v) := by
    push_cast
    ring
  simp_rw [he]
  have his : Integrable (fun v : ℝ => (Real.exp (-x*Real.cosh (c*v)):ℂ)*g v-g v) := (integrable_cutoff c g hx).sub g.integrable
  rw [integral_add his (hi.const_mul x),
    integral_sub (integrable_cutoff c g hx) g.integrable,integral_const_mul,hg,hcosh,mul_zero,add_zero,sub_zero]
  rfl

/-- Two actual cancellations and an actual fractional cosh moment imply small-height power decay. -/
theorem power_bound (c : ℝ) (g : 𝓢(ℝ,ℂ)) (hg : (∫v : ℝ,g v)=0)
    (hi : Integrable (fun v : ℝ => (Real.cosh (c*v):ℂ)*g v))
    (hcosh : (∫v : ℝ,(Real.cosh (c*v):ℂ)*g v)=0)
    (hp : Integrable (fun v : ℝ => (Real.cosh (c*v))^(5/4:ℝ)*‖g v‖)) {x : ℝ} (hx : 0≤x) :
    ‖laplace c g x‖≤(∫v : ℝ,(Real.cosh (c*v))^(5/4:ℝ)*‖g v‖)*x^(5/4:ℝ) := by
  rw [subtract_linear c g hg hi hcosh hx]
  have hb (v : ℝ) : ‖((Real.exp (-x*Real.cosh (c*v))-1+x*Real.cosh (c*v):ℝ):ℂ)*g v‖≤
      x^(5/4:ℝ)*((Real.cosh (c*v))^(5/4:ℝ)*‖g v‖) := by
    rw [norm_mul]
    have hr := remainder_bound (mul_nonneg hx (Real.cosh_pos (c*v)).le)
    rw [←neg_mul,Real.mul_rpow hx (Real.cosh_pos (c*v)).le] at hr
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have h := norm_integral_le_of_norm_le (hp.const_mul (x^(5/4:ℝ))) (Filter.Eventually.of_forall hb)
  rw [integral_const_mul] at h
  exact h.trans_eq (mul_comm _ _)

end DirichletWeylBound.CoshLaplacePowerBound
