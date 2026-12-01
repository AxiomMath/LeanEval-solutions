module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestFourierCancellation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLaplacePowerBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogExponentialMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowTestSeedExponential
open Complex MeasureTheory Set LowTestFourierCancellation
open scoped SchwartzMap FourierTransform

/-- The original logarithmic profile uses exactly the scale c=2pi. -/
lemma profile_eq_synthesis (T : ℝ) (hT : 0<T) (r : ℝ) :
    OriginalKLLowTest.profile T hT r=
      KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ))
        (2*Real.pi*Real.exp r) := by
  simpa only [OriginalKLLowTest.profile,Real.log_exp] using OriginalKLWholelinePacket.scaledProfile_log
    (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) (OriginalKLLowTest.packet_even T)
    (LowTestSchwartzPacket.weightedProfile T hT) (OriginalKLLowTest.weighted_eq T hT)
    (c:=2*Real.pi) (y:=Real.exp r) (by positivity) (Real.exp_pos r)

lemma synthesis_eq_laplace (T : ℝ) (hT : 0<T) {x : ℝ} (hx : 0<x) :
    KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x=
      (1/Real.pi:ℂ)*SchwartzCoshCancellation.laplace (2*Real.pi) (inverse T hT) x :=
  KLWholelineFourier.synthesis_eq _ (OriginalKLLowTest.packet_even T)
    (LowTestSchwartzPacket.weightedProfile T hT) (OriginalKLLowTest.weighted_eq T hT) hx

def smallConstant (T : ℝ) (hT : 0<T) : ℝ :=
  (1/Real.pi)*(∫v : ℝ,(Real.cosh (2*Real.pi*v))^(5/4:ℝ)*‖inverse T hT v‖)

def boundedConstant (T : ℝ) (hT : 0<T) : ℝ := (1/Real.pi)*(∫v : ℝ,‖inverse T hT v‖)

lemma smallConstant_nonneg (T : ℝ) (hT : 0<T) : 0≤smallConstant T hT := by
  unfold smallConstant
  exact mul_nonneg (by positivity) (integral_nonneg fun v => by positivity)
lemma boundedConstant_nonneg (T : ℝ) (hT : 0<T) : 0≤boundedConstant T hT :=
  mul_nonneg (by positivity) (integral_nonneg fun v => norm_nonneg _)

/-- The actual noncompact low-test synthesis has genuine power 5/4 at small positive height. -/
theorem synthesis_power_bound (T : ℝ) (hT : 0<T) {x : ℝ} (hx : 0<x) :
    ‖KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x‖≤
      smallConstant T hT*x^(5/4:ℝ) := by
  rw [synthesis_eq_laplace T hT hx,norm_mul]
  have hn : ‖(1/Real.pi:ℂ)‖=(1/Real.pi:ℝ) := by simp [Real.pi_pos.le]
  rw [hn]
  have h := CoshLaplacePowerBound.power_bound (2*Real.pi) (inverse T hT) (integral_zero T hT)
    (integrable_cosh T hT) (integral_cosh_zero T hT) (integrable_power T hT) hx.le
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤1/Real.pi)).trans_eq (by unfold smallConstant;ring)

theorem synthesis_exp_bound (T : ℝ) (hT : 0<T) {x : ℝ} (hx : 0<x) :
    ‖KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x‖≤
      boundedConstant T hT*Real.exp (-x) := by
  rw [synthesis_eq_laplace T hT hx,norm_mul]
  have hn : ‖(1/Real.pi:ℂ)‖=(1/Real.pi:ℝ) := by simp [Real.pi_pos.le]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left (SchwartzCoshCancellation.exp_bound (2*Real.pi) (inverse T hT) hx.le)
    (by positivity : (0:ℝ)≤1/Real.pi)).trans_eq (by unfold boundedConstant;ring)

lemma profile_small (T : ℝ) (hT : 0<T) (r : ℝ) :
    ‖OriginalKLLowTest.profile T hT r‖≤
      (smallConstant T hT*(2*Real.pi)^(5/4:ℝ))*Real.exp ((5/4)*r) := by
  rw [profile_eq_synthesis]
  have h := synthesis_power_bound T hT (x:=2*Real.pi*Real.exp r) (by positivity)
  rw [Real.mul_rpow (by positivity) (Real.exp_pos r).le,←Real.exp_mul] at h
  simpa only [mul_assoc,mul_comm r (5/4:ℝ)] using h

lemma profile_bounded (T : ℝ) (hT : 0<T) (r : ℝ) :
    ‖OriginalKLLowTest.profile T hT r‖≤boundedConstant T hT := by
  rw [profile_eq_synthesis]
  exact (synthesis_exp_bound T hT (x:=2*Real.pi*Real.exp r) (by positivity)).trans
    (mul_le_of_le_one_right (boundedConstant_nonneg T hT) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- A concrete finite constant gives the global exponential logarithmic envelope. -/
theorem global_bound (T : ℝ) (hT : 0<T) : ∃C : ℝ,0≤C ∧ ∀r : ℝ,
    ‖OriginalKLLowTest.profile T hT r‖≤C*Real.exp r := by
  refine ⟨smallConstant T hT*(2*Real.pi)^(5/4:ℝ)+boundedConstant T hT,?_,?_⟩
  · exact add_nonneg (mul_nonneg (smallConstant_nonneg T hT) (Real.rpow_nonneg (by positivity) _)) (boundedConstant_nonneg T hT)
  · exact LogExponentialMoment.global_bound
      (mul_nonneg (smallConstant_nonneg T hT) (Real.rpow_nonneg (by positivity) _))
      (boundedConstant_nonneg T hT) (profile_small T hT) (profile_bounded T hT)

/-- The actual original lowTest profile has the exponential moment needed by the modulus majorant. -/
theorem integrable_moment (T : ℝ) (hT : 0<T) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖OriginalKLLowTest.profile T hT r‖) :=
  LogExponentialMoment.integrable_moment (OriginalKLLowTest.profile T hT).continuous
    (mul_nonneg (smallConstant_nonneg T hT) (Real.rpow_nonneg (by positivity) _))
    (boundedConstant_nonneg T hT) (profile_small T hT) (profile_bounded T hT)

/-- Exact original seed and both genuine exponential estimates, with no envelope premise. -/
theorem original_seed_bounds (T : ℝ) (hT : 0<T) :
    OriginalKLLowTest.seed T=LogSchwartzSeed.seed (OriginalKLLowTest.profile T hT) ∧
    (∃C : ℝ,0≤C ∧ ∀r : ℝ,‖OriginalKLLowTest.profile T hT r‖≤C*Real.exp r) ∧
    Integrable (fun r : ℝ => Real.exp (-r)*‖OriginalKLLowTest.profile T hT r‖) :=
  ⟨OriginalKLLowTest.seed_eq T hT,global_bound T hT,integrable_moment T hT⟩

end DirichletWeylBound.LowTestSeedExponential
