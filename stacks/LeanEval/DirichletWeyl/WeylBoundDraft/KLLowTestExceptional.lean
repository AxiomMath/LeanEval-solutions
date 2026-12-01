module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLComplexForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLLowTestExceptional
open Complex Set MeasureTheory

def synthesis (T : ℝ) : ℝ→ℂ :=
  KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ))

lemma continuous (T : ℝ) (hT : 0<T) : ContinuousOn (synthesis T) (Ioi 0) := by
  have h := KLWholelineInversion.continuous_positive
    (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ))
    (LowTestSquareRootPacket.continuous_real T)
    (LowTestSchwartzPacket.weightedProfile T hT) (OriginalKLLowTest.weighted_eq T hT)
  exact continuousOn_iff_continuous_domRestrict.mpr h

lemma real_inversion (T : ℝ) (hT : 0<T) (t : ℝ) :
    KLComplexForward.value (synthesis T) (t:ℂ)=LowTestSquareRootPacket.packet T (t:ℂ) := by
  change KLHilbertCompactAPI.forwardIntegral (synthesis T) t=_
  unfold synthesis
  rw [KLWholelineInversion.inversion_abs _ (LowTestSquareRootPacket.continuous_real T)
    (OriginalKLLowTest.packet_even T) (LowTestSchwartzPacket.weightedProfile T hT)
    (OriginalKLLowTest.weighted_eq T hT)]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,ofReal_neg,LowTestSquareRootPacket.even]

/-- Actual low-test inversion on the exceptional strip, under its explicit spatial moment. -/
theorem inversion (T : ℝ) (hT : 0<T)
    (hi : IntegrableOn (fun x : ℝ => ‖synthesis T x‖/x^2) (Ioi 0))
    {z : ℂ} (hz : |z.im|<1) :
    KLComplexForward.value (synthesis T) z=LowTestSquareRootPacket.packet T z := by
  apply KLComplexForward.eqOn_of_real (continuous T hT) hi _ (real_inversion T hT) hz
  intro w hw
  apply LowTestSquareRootPacket.analyticAt
  change |w.im|<1 at hw
  change |w.im|<3/2
  exact hw.trans (by norm_num)

lemma profile_apply (T : ℝ) (hT : 0<T) (r : ℝ) :
    OriginalKLLowTest.profile T hT r=synthesis T ((2*Real.pi)*Real.exp r) := by
  have h := OriginalKLWholelinePacket.scaledProfile_log
    (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) (OriginalKLLowTest.packet_even T)
    (LowTestSchwartzPacket.weightedProfile T hT) (OriginalKLLowTest.weighted_eq T hT)
    (by positivity : 0<2*Real.pi) (Real.exp_pos r)
  simpa only [Real.log_exp,OriginalKLLowTest.profile,synthesis] using h

/-- Exact logarithmic and scaling changes of variables transfer the genuine arithmetic moment. -/
theorem moment_of_profile (T : ℝ) (hT : 0<T)
    (hi : Integrable (fun r : ℝ => Real.exp (-r)*‖OriginalKLLowTest.profile T hT r‖)) :
    IntegrableOn (fun x : ℝ => ‖synthesis T x‖/x^2) (Ioi 0) := by
  have hc : 0<2*Real.pi := by positivity
  have hscale : IntegrableOn (fun y : ℝ =>
      ‖synthesis T ((2*Real.pi)*y)‖/((2*Real.pi)*y)^2) (Ioi 0) := by
    apply (integrable_comp_exp (fun y : ℝ =>
      ‖synthesis T ((2*Real.pi)*y)‖/((2*Real.pi)*y)^2)).mp
    apply (hi.const_mul ((2*Real.pi)^2)⁻¹).congr
    filter_upwards [] with r
    rw [profile_apply,Real.exp_neg,smul_eq_mul]
    field_simp
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => ‖synthesis T x‖/x^2) 0 hc).mp hscale
  simpa only [mul_zero] using h

end DirichletWeylBound.KLLowTestExceptional
