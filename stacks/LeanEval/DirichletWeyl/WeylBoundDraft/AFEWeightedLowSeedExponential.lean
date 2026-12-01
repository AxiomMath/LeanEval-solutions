module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAFEWeightedLow
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLaplacePowerBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogExponentialMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowSeedExponential
open Complex MeasureTheory Set AFEWeightedLowFourier
open scoped SchwartzMap FourierTransform

/-- The original logarithmic profile uses exactly the scale c=2pi. -/
lemma profile_eq_synthesis {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (r : ℝ) :
    OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r=
      KLCompactIsometry.synthesis (AFEWeightedLowPacket.packet T χ j x)
        (2*Real.pi*Real.exp r) := by
  simpa only [OriginalKLAFEWeightedLow.profile,Real.log_exp] using OriginalKLWholelinePacket.scaledProfile_log
    (AFEWeightedLowPacket.packet T χ j x) (AFEWeightedLowPacket.even T χ j x)
    (AFEWeightedLowSchwartz.profile T hT χ j hj x hx) (OriginalKLAFEWeightedLow.weighted_eq T hT χ j hj x hx)
    (c:=2*Real.pi) (y:=Real.exp r) (by positivity) (Real.exp_pos r)

lemma synthesis_eq_laplace {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {u : ℝ} (hu : 0<u) :
    KLCompactIsometry.synthesis (AFEWeightedLowPacket.packet T χ j x) u=
      (1/Real.pi:ℂ)*SchwartzCoshCancellation.laplace (2*Real.pi) (inverse T hT χ j hj x hx) u :=
  KLWholelineFourier.synthesis_eq _ (AFEWeightedLowPacket.even T χ j x)
    (AFEWeightedLowSchwartz.profile T hT χ j hj x hx) (OriginalKLAFEWeightedLow.weighted_eq T hT χ j hj x hx) hu

def smallConstant {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : ℝ :=
  (1/Real.pi)*(∫v : ℝ,(Real.cosh (2*Real.pi*v))^(5/4:ℝ)*‖inverse T hT χ j hj x hx v‖)

def boundedConstant {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : ℝ := (1/Real.pi)*(∫v : ℝ,‖inverse T hT χ j hj x hx v‖)

lemma smallConstant_nonneg {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : 0≤smallConstant T hT χ j hj x hx := by
  unfold smallConstant
  exact mul_nonneg (by positivity) (integral_nonneg fun v => by positivity)
lemma boundedConstant_nonneg {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : 0≤boundedConstant T hT χ j hj x hx :=
  mul_nonneg (by positivity) (integral_nonneg fun v => norm_nonneg _)

/-- The actual noncompact low-test synthesis has genuine power 5/4 at small positive height. -/
theorem synthesis_power_bound {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {u : ℝ} (hu : 0<u) :
    ‖KLCompactIsometry.synthesis (AFEWeightedLowPacket.packet T χ j x) u‖≤
      smallConstant T hT χ j hj x hx*u^(5/4:ℝ) := by
  rw [synthesis_eq_laplace T hT χ j hj x hx hu,norm_mul]
  have hn : ‖(1/Real.pi:ℂ)‖=(1/Real.pi:ℝ) := by simp [Real.pi_pos.le]
  rw [hn]
  have h := CoshLaplacePowerBound.power_bound (2*Real.pi) (inverse T hT χ j hj x hx) (integral_zero T hT χ j hj x hx)
    (integrable_cosh T hT χ j hj x hx) (integral_cosh_zero T hT χ j hj x hx) (integrable_power T hT χ j hj x hx) hu.le
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤1/Real.pi)).trans_eq (by unfold smallConstant;ring)

theorem synthesis_exp_bound {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {u : ℝ} (hu : 0<u) :
    ‖KLCompactIsometry.synthesis (AFEWeightedLowPacket.packet T χ j x) u‖≤
      boundedConstant T hT χ j hj x hx*Real.exp (-u) := by
  rw [synthesis_eq_laplace T hT χ j hj x hx hu,norm_mul]
  have hn : ‖(1/Real.pi:ℂ)‖=(1/Real.pi:ℝ) := by simp [Real.pi_pos.le]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left (SchwartzCoshCancellation.exp_bound (2*Real.pi) (inverse T hT χ j hj x hx) hu.le)
    (by positivity : (0:ℝ)≤1/Real.pi)).trans_eq (by unfold boundedConstant;ring)

lemma profile_small {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (r : ℝ) :
    ‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤
      (smallConstant T hT χ j hj x hx*(2*Real.pi)^(5/4:ℝ))*Real.exp ((5/4)*r) := by
  rw [profile_eq_synthesis]
  have h := synthesis_power_bound T hT χ j hj x hx (u:=2*Real.pi*Real.exp r) (by positivity)
  rw [Real.mul_rpow (by positivity) (Real.exp_pos r).le,←Real.exp_mul] at h
  simpa only [mul_assoc,mul_comm r (5/4:ℝ)] using h

lemma profile_bounded {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (r : ℝ) :
    ‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤boundedConstant T hT χ j hj x hx := by
  rw [profile_eq_synthesis]
  exact (synthesis_exp_bound T hT χ j hj x hx (u:=2*Real.pi*Real.exp r) (by positivity)).trans
    (mul_le_of_le_one_right (boundedConstant_nonneg T hT χ j hj x hx) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- A concrete finite constant gives the global exponential logarithmic envelope. -/
theorem global_bound {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : ∃C : ℝ,0≤C ∧ ∀r : ℝ,
    ‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤C*Real.exp r := by
  refine ⟨smallConstant T hT χ j hj x hx*(2*Real.pi)^(5/4:ℝ)+boundedConstant T hT χ j hj x hx,?_,?_⟩
  · exact add_nonneg (mul_nonneg (smallConstant_nonneg T hT χ j hj x hx) (Real.rpow_nonneg (by positivity) _)) (boundedConstant_nonneg T hT χ j hj x hx)
  · exact LogExponentialMoment.global_bound
      (mul_nonneg (smallConstant_nonneg T hT χ j hj x hx) (Real.rpow_nonneg (by positivity) _))
      (boundedConstant_nonneg T hT χ j hj x hx) (profile_small T hT χ j hj x hx) (profile_bounded T hT χ j hj x hx)

/-- The actual original lowTest profile has the exponential moment needed by the modulus majorant. -/
theorem integrable_moment {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖) :=
  LogExponentialMoment.integrable_moment (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous
    (mul_nonneg (smallConstant_nonneg T hT χ j hj x hx) (Real.rpow_nonneg (by positivity) _))
    (boundedConstant_nonneg T hT χ j hj x hx) (profile_small T hT χ j hj x hx) (profile_bounded T hT χ j hj x hx)

/-- Exact original seed and both genuine exponential estimates, with no envelope premise. -/
theorem original_seed_bounds {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    OriginalKLAFEWeightedLow.seed T χ j x=LogSchwartzSeed.seed (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx) ∧
    (∃C : ℝ,0≤C ∧ ∀r : ℝ,‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤C*Real.exp r) ∧
    Integrable (fun r : ℝ => Real.exp (-r)*‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖) :=
  ⟨OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,global_bound T hT χ j hj x hx,integrable_moment T hT χ j hj x hx⟩

end DirichletWeylBound.AFEWeightedLowSeedExponential
