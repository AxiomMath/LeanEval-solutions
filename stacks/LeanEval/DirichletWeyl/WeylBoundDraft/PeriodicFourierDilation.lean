module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicMeanTranslation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicFourierTransfer
open MeasureTheory CuspFourierPhase

lemma phase_fraction_eq_one (p : ℕ) (hp : 0 < p) (n : ℤ) :
    phase n (1/(p:ℝ))=1 ↔ (p:ℤ) ∣ n := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0
  constructor
  · intro he
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
    have hc : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hn : (n:ℂ)/(p:ℂ)=(k:ℂ) := by
      apply mul_left_cancel₀ hc
      change frequency n*(↑((1:ℝ)/p):ℂ)=(k:ℂ)*(2*Real.pi*Complex.I) at hk
      convert hk using 1
      · simp only [frequency,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
        ring
      · ring
    refine ⟨k,?_⟩
    have heq := (div_eq_iff hpC).mp hn
    exact_mod_cast heq.trans (mul_comm _ _)
  · rintro ⟨k,rfl⟩
    rw [← phase_mul_nat]
    have he : (p:ℝ)*(1/p)=1 := by field_simp
    rw [he]
    simpa only [zero_add,phase,mul_zero,Complex.ofReal_zero,Complex.exp_zero] using periodic k 0

lemma dilation_periodic (p : ℕ) {f : ℝ → ℂ} (hf : Function.Periodic f 1) :
    Function.Periodic (fun x => f ((p:ℝ)*x)) 1 := by
  intro x
  change f ((p:ℝ)*(x+1))=f ((p:ℝ)*x)
  simpa only [mul_add,mul_one,Nat.cast_ofNat] using (hf.nat_mul p ((p:ℝ)*x))

/-- Frequencies not divisible by p vanish under dilation by p. -/
theorem coeff_dilation_not_dvd (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hf : Function.Periodic f 1) (n : ℤ) (hn : ¬ (p:ℤ) ∣ n) :
    coeff (fun x => f ((p:ℝ)*x)) n=0 := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hc : phase (-n) (1/(p:ℝ)) ≠ 1 := by
    intro he
    exact hn (dvd_neg.mp ((phase_fraction_eq_one p hp (-n)).mp he))
  have ht := PeriodicMeanTranslation.integral (weighted_periodic (dilation_periodic p hf) n) (1/(p:ℝ))
  have he (x : ℝ) : phase (-n) (x+1/(p:ℝ))*f ((p:ℝ)*(x+1/(p:ℝ))) =
      phase (-n) (1/(p:ℝ))*(phase (-n) x*f ((p:ℝ)*x)) := by
    rw [phase_add]
    have hpx : (p:ℝ)*(x+1/(p:ℝ))=(p:ℝ)*x+1 := by field_simp
    rw [hpx,hf]
    ring
  change (∫ x in Set.Ico (0:ℝ) 1, phase (-n) (x+1/(p:ℝ))*f ((p:ℝ)*(x+1/(p:ℝ)))) = _ at ht
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  by_contra h
  apply hc
  apply mul_right_cancel₀ h
  simpa only [one_mul,coeff] using ht

/-- At divisible frequencies dilation gives exactly the quotient-frequency coefficient. -/
theorem coeff_dilation_mul (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    coeff (fun x => f ((p:ℝ)*x)) ((p:ℤ)*n)=coeff f n := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0
  rw [coeff_interval,coeff_interval]
  simp_rw [neg_mul_eq_mul_neg,← phase_mul_nat]
  rw [intervalIntegral.integral_comp_mul_left (fun x => phase (-n) x*f x) hp0]
  have hh := (weighted_periodic hfper n).intervalIntegral_add_zsmul_eq (p:ℤ) 0
    (integrable_all (weighted_periodic hfper n) (weighted_integrable hf n))
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_one] at hh
  simp only [mul_zero,mul_one]
  rw [hh]
  simp [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,hpC]

/-- Exact Fourier action of dilation, including every negative and zero frequency. -/
theorem coeff_dilation (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    coeff (fun x => f ((p:ℝ)*x)) n =
      if (p:ℤ) ∣ n then coeff f (n/(p:ℤ)) else 0 := by
  split_ifs with hn
  · have he : (p:ℤ)*(n/(p:ℤ))=n := Int.mul_ediv_cancel' hn
    conv_lhs => rw [← he]
    exact coeff_dilation_mul p hp hfper hf _
  · exact coeff_dilation_not_dvd p hp hfper n hn

end DirichletWeylBound.PeriodicFourierTransfer
