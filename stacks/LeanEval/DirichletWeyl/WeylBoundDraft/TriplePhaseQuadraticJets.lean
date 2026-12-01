module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryMoments
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseQuadraticJets
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap TriplePhaseStationaryRemainder
open TripleStationaryMoments FourierProfileCalculus

lemma moment_nonneg (H : SchwartzMap Vector ℂ) (n : ℕ) : 0 ≤ moment H n :=
  integral_nonneg (fun ξ => by positivity)

/-- The Fourier-side quadratic oscillation, parameterized by reciprocal stationary scale. -/
def kernel (s : ℝ) (H : SchwartzMap Vector ℂ) (ξ : Vector) (y : ℝ) : ℂ :=
  (𝓕 H) ξ * Complex.exp (I*((y*quadratic s ξ : ℝ) : ℂ))

def profile (s : ℝ) (H : SchwartzMap Vector ℂ) (y : ℝ) : ℂ :=
  ∫ ξ : Vector, kernel s H ξ y

lemma contDiff_kernel (s : ℝ) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    ContDiff ℝ ∞ (kernel s H ξ) := by
  exact contDiff_const.mul ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))).cexp)

lemma continuous_kernel_spatial (s : ℝ) (H : SchwartzMap Vector ℂ) (y : ℝ) :
    Continuous (fun ξ => kernel s H ξ y) := by
  unfold kernel quadratic
  fun_prop

/-- Exact scalar derivative kernel, including its phase and every power of the quadratic form. -/
lemma iteratedDeriv_kernel (s : ℝ) (H : SchwartzMap Vector ℂ) (ξ : Vector) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (kernel s H ξ) y =
      (𝓕 H) ξ * (I*(quadratic s ξ : ℂ))^n * Complex.exp (I*((y*quadratic s ξ : ℝ) : ℂ)) := by
  induction n generalizing y with
  | zero => simp [kernel]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (kernel s H ξ) = fun y : ℝ =>
        (𝓕 H) ξ * (I*(quadratic s ξ : ℂ))^n * Complex.exp (I*((y*quadratic s ξ : ℝ) : ℂ)) := funext ih
    rw [he]
    have hd := (((((hasDerivAt_id y).mul_const (quadratic s ξ)).ofReal_comp).const_mul I).cexp).const_mul
      ((𝓕 H) ξ * (I*(quadratic s ξ : ℂ))^n)
    convert hd.deriv using 1 <;> simp [pow_succ]; ring

lemma norm_kernel_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ)
    (ξ : Vector) (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n (kernel s H ξ) y‖ ≤ ‖ξ‖^(2*n) * ‖(𝓕 H) ξ‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_kernel,
    norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
  calc
    _ ≤ ‖(𝓕 H) ξ‖ * (‖ξ‖^2)^n := by gcongr; exact abs_quadratic_le hs ξ
    _ = _ := by rw [← pow_mul]; ring

lemma integrable_kernel_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) (n : ℕ) (y : ℝ) :
    Integrable (fun ξ : Vector => iteratedFDeriv ℝ n (kernel s H ξ) y) := by
  apply (integrable_moment H (2*n)).mono'
  · exact (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv (kernel s H)
      (fun y => (continuous_kernel_spatial s H y).stronglyMeasurable)
      (contDiff_kernel s H) n y).aestronglyMeasurable
  · exact Eventually.of_forall (fun ξ => norm_kernel_jet hs H ξ n y)

/-- Differentiation of every order under the actual quadratic oscillatory integral. -/
theorem taylor_profile {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) :
    HasFTaylorSeriesUpTo ∞ (profile s H)
      (fun y n => ∫ ξ : Vector, iteratedFDeriv ℝ n (kernel s H ξ) y) := by
  apply JointSmoothIntegral.hasFTaylorSeries_integral_of_dominated_jets volume
  · exact contDiff_kernel s H
  · intro n y
    exact (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv (kernel s H)
      (fun y => (continuous_kernel_spatial s H y).stronglyMeasurable)
      (contDiff_kernel s H) n y).aestronglyMeasurable
  · intro n
    exact ⟨fun ξ : Vector => ‖ξ‖^(2*n)*‖(𝓕 H) ξ‖, integrable_moment H (2*n),
      fun ξ y => norm_kernel_jet hs H ξ n y⟩

lemma contDiff_profile {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) :
    ContDiff ℝ ∞ (profile s H) := (taylor_profile hs H).contDiff

/-- Uniform phase-parameter jet control by the true Fourier moments; no powers of the stationary scale. -/
theorem norm_profile_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n (profile s H) y‖ ≤ moment H (2*n) := by
  rw [← (taylor_profile hs H).eq_iteratedFDeriv (m := n) (by simp) y]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono (integrable_kernel_jet hs H n y).norm (integrable_moment H (2*n))
    (fun ξ => norm_kernel_jet hs H ξ n y)

/-- Finite spatial derivative masses give a uniform bound for an arbitrary reciprocal phase jet. -/
theorem exists_profile_jet_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ 2*n+4, TriplePhaseStationaryMoment.derivativeMass H i ≤ B) →
      ∀ y : ℝ, ‖iteratedFDeriv ℝ n (profile s H) y‖ ≤ C*B := by
  obtain ⟨C,hC,hb⟩ := exists_moment_bound (2*n)
  exact ⟨C,hC,fun s hs H B hB hmass y => (norm_profile_jet hs H n y).trans (hb H B hB hmass)⟩

end DirichletWeylBound.TriplePhaseQuadraticJets
