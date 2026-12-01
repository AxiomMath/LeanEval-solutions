module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryQuadratic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter Real
open scoped Topology ContDiff FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TriplePhaseStationaryRemainder
open TriplePhaseStationaryGaussian TriplePhaseStationaryQuadratic TriplePhaseStationaryMoment
open TriplePhaseStationaryMap (quadratic)

lemma abs_quadratic_le {s : ℝ} (hs : s^2=1) (ξ : Vector) : |quadratic s ξ|≤‖ξ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  apply abs_le.mpr
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> unfold quadratic <;>
    constructor <;> nlinarith [sq_nonneg (ξ 0),sq_nonneg (ξ 1),sq_nonneg (ξ 2)]

def dualPhase (s x : ℝ) (ξ : Vector) : ℂ := Complex.exp (I*((-2*Real.pi^2/x*quadratic s ξ : ℝ) : ℂ))

def spatialPhase (s x : ℝ) (u : Vector) : ℂ := Complex.exp (I*((x*quadratic s u/2 : ℝ) : ℂ))

lemma norm_dualPhase (s x : ℝ) (ξ : Vector) : ‖dualPhase s x ξ‖=1 := Complex.norm_exp_I_mul_ofReal _
lemma norm_spatialPhase (s x : ℝ) (u : Vector) : ‖spatialPhase s x u‖=1 := Complex.norm_exp_I_mul_ofReal _

lemma norm_dual_sub_one {s x : ℝ} (hs : s^2=1) (hx : 0<x) (ξ : Vector) :
    ‖dualPhase s x ξ-1‖≤(2*Real.pi^2/x)*‖ξ‖^2 := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ)≤2),
    abs_of_nonneg (sq_nonneg Real.pi),abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left (abs_quadratic_le hs ξ) (by positivity)

lemma integrable_dualPhase (H : SchwartzMap Vector ℂ) (s x : ℝ) :
    Integrable (fun ξ : Vector => (𝓕 H) ξ*dualPhase s x ξ) := by
  have hc : Continuous (fun ξ : Vector => (𝓕 H) ξ*dualPhase s x ξ) := by
    unfold dualPhase quadratic
    fun_prop
  apply ((𝓕 H : SchwartzMap Vector ℂ).integrable (μ := volume)).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by rw [norm_mul,norm_dualPhase,mul_one]

lemma integrable_spatialPhase (H : SchwartzMap Vector ℂ) (s x : ℝ) :
    Integrable (fun u : Vector => H u*spatialPhase s x u) := by
  have hc : Continuous (fun u : Vector => H u*spatialPhase s x u) := by
    unfold spatialPhase quadratic
    fun_prop
  apply H.integrable.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun u => by rw [norm_mul,norm_spatialPhase,mul_one]

lemma integral_fourier (H : SchwartzMap Vector ℂ) : (∫ ξ : Vector, (𝓕 H) ξ)=H 0 := by
  have h := congrArg (fun f : Vector → ℂ => f 0)
    (H.continuous.fourierInv_fourier_eq H.integrable (𝓕 H).integrable)
  rw [fourierInv_eq_fourier_neg,neg_zero,Real.fourier_eq'] at h
  simpa [PiLp.inner_apply,← SchwartzMap.fourier_coe H] using h

lemma dual_remainder {s x : ℝ} (hs : s^2=1) (hx : 0<x) (H : SchwartzMap Vector ℂ) :
    ‖(∫ ξ : Vector, (𝓕 H) ξ*dualPhase s x ξ)-H 0‖≤(2*Real.pi^2/x)*secondMoment H := by
  rw [← integral_fourier H,← integral_sub (integrable_dualPhase H s x) (𝓕 H).integrable]
  apply (norm_integral_le_integral_norm _).trans
  rw [secondMoment,← integral_const_mul]
  apply integral_mono
  · exact ((integrable_dualPhase H s x).sub (𝓕 H).integrable).norm
  · exact (integrable_secondMoment H).const_mul _
  · intro ξ
    dsimp only
    rw [← mul_sub_one,norm_mul]
    calc
      _ ≤ ‖(𝓕 H) ξ‖*((2*Real.pi^2/x)*‖ξ‖^2) :=
        mul_le_mul_of_nonneg_left (norm_dual_sub_one hs hx ξ) (norm_nonneg _)
      _ = _ := by ring

/-- Quantitative three-dimensional stationary remainder from the actual Fourier second moment. -/
theorem stationary_remainder {s x : ℝ} (hs : s^2=1) (hx : 0<x) (H : SchwartzMap Vector ℂ) :
    ‖(∫ u : Vector, H u*spatialPhase s x u)-
      (Real.sqrt (2*Real.pi/x) : ℂ)^3*Complex.exp (-I*s*Real.pi/4)*H 0‖ ≤
        (Real.sqrt (2*Real.pi/x))^3*(2*Real.pi^2/x)*secondMoment H := by
  have hid := stationary_identity H hs hx
  change (∫ u : Vector, H u*spatialPhase s x u)=
    (Real.sqrt (2*Real.pi/x) : ℂ)^3*Complex.exp (-I*s*Real.pi/4)*
      (∫ ξ : Vector, (𝓕 H : SchwartzMap Vector ℂ) ξ*dualPhase s x ξ) at hid
  rw [hid]
  rw [← mul_sub,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : -I*(s : ℂ)*Real.pi/4=I*((-s*Real.pi/4 : ℝ) : ℂ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dual_remainder hs hx H) (by positivity)

end DirichletWeylBound.TriplePhaseStationaryRemainder
