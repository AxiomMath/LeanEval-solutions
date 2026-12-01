module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIKConnection
public import Mathlib.Analysis.Analytic.IsolatedZeros

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselSpectralComplex

open Complex MeasureTheory Set Filter Metric
open scoped Topology

def kIntegrand (ν z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-z*Complex.cosh (u : ℂ)+ν*(u : ℂ))

def besselk (ν z : ℂ) : ℂ := (1/2 : ℂ)*∫ u : ℝ, kIntegrand ν z u

lemma kIntegrand_real (ν : ℂ) (x u : ℝ) : kIntegrand ν (x : ℂ) u = BesselK.integrand ν x u := rfl

lemma besselk_real (ν : ℂ) (x : ℝ) : besselk ν (x : ℂ) = BesselK.K ν x := rfl

lemma norm_kIntegrand (ν z : ℂ) (u : ℝ) :
    ‖kIntegrand ν z u‖ = ‖BesselK.integrand ν z.re u‖ := by
  rw [kIntegrand,Complex.norm_exp,BesselK.norm_integrand,← Complex.ofReal_cosh]
  congr 1
  simp

lemma continuous_kIntegrand (ν z : ℂ) : Continuous (kIntegrand ν z) := by
  unfold kIntegrand
  fun_prop

lemma integrable_kIntegrand (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : Integrable (kIntegrand ν z) := by
  exact (BesselK.integrable_integrand ν hz).norm.mono' (continuous_kIntegrand ν z).aestronglyMeasurable
    (Eventually.of_forall (fun u => (norm_kIntegrand ν z u).le))

lemma norm_cosh_mul_kIntegrand_le {a : ℝ} (ha : 0 < a) (ν : ℂ) {z : ℂ} (hz : a ≤ z.re) (u : ℝ) :
    ‖-Complex.cosh (u : ℂ)*kIntegrand ν z u‖ ≤ BesselK.gaussian a (|ν.re|+1) u := by
  rw [norm_mul,norm_neg,norm_kIntegrand,← norm_mul]
  exact BesselK.norm_mul_integrand_le ha hz le_rfl u (BesselK.norm_cosh_real_le u)

lemma hasDerivAt_kIntegrand (ν z : ℂ) (u : ℝ) :
    HasDerivAt (fun z => kIntegrand ν z u) (-Complex.cosh (u : ℂ)*kIntegrand ν z u) z := by
  have h := (((hasDerivAt_id z).neg.mul_const (Complex.cosh (u : ℂ))).add_const (ν*(u : ℂ))).cexp
  have h2 : HasDerivAt (fun z => kIntegrand ν z u) _ z := h
  refine h2.congr_deriv ?_
  simp only [kIntegrand, Pi.neg_apply, id_eq]
  ring

lemma hasDerivAt_besselk (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselk ν) ((1/2 : ℂ)*∫ u : ℝ, -Complex.cosh (u : ℂ)*kIntegrand ν z u) z := by
  let S : Set ℂ := {w | z.re/2 < w.re}
  have hn : S ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp [S]; linarith)
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (kIntegrand ν w) :=
    Eventually.of_forall (fun w => (continuous_kIntegrand ν w).aestronglyMeasurable)
  have hdmeas : AEStronglyMeasurable (fun u : ℝ => -Complex.cosh (u : ℂ)*kIntegrand ν z u) :=
    (by unfold kIntegrand; fun_prop : Continuous _).aestronglyMeasurable
  have hb : ∀ᵐ u : ℝ, ∀ w ∈ S, ‖-Complex.cosh (u : ℂ)*kIntegrand ν w u‖ ≤
      BesselK.gaussian (z.re/2) (|ν.re|+1) u :=
    Eventually.of_forall (fun u w hw => norm_cosh_mul_kIntegrand_le (by positivity) ν hw.le u)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas (integrable_kIntegrand ν hz)
    hdmeas hb (BesselK.integrable_gaussian (by positivity) _) 
    (Eventually.of_forall (fun u w _ => hasDerivAt_kIntegrand ν w u))).2).const_mul (1/2 : ℂ)

def iIntegrand (k : ℕ) (ν z : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ)^k*Complex.exp (z*(u : ℂ))*BesselJ.weight ν u

def iIntegral (k : ℕ) (ν z : ℂ) : ℂ := ∫ u in Ioo (-1 : ℝ) 1, iIntegrand k ν z u

def besseli (ν z : ℂ) : ℂ :=
  (z/2)^ν/((Real.sqrt Real.pi : ℂ)*Complex.Gamma (ν+1/2))*iIntegral 0 ν z

lemma besseli_real (ν : ℂ) (x : ℝ) : besseli ν (x : ℂ) = BesselI.besseli ν x := by
  simp only [besseli,BesselI.besseli,BesselJ.normalization,iIntegral,BesselI.angularIntegral,
    iIntegrand,BesselI.angularJet,Complex.ofReal_div,Complex.ofReal_ofNat]

lemma integrable_iIntegrand (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (z : ℂ) :
    IntegrableOn (iIntegrand k ν z) (Ioo (-1) 1) := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    ((BesselJ.intervalIntegrable_weight hν).continuousOn_mul
      (show ContinuousOn (fun u : ℝ => (u : ℂ)^k*Complex.exp (z*(u : ℂ)))
        (uIcc (-1) 1) from (by fun_prop : Continuous _).continuousOn))

lemma norm_iIntegrand_le (k : ℕ) (ν z : ℂ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖iIntegrand k ν z u‖ ≤ Real.exp ‖z‖*‖BesselJ.weight ν u‖ := by
  have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2.le⟩
  have hp : |u|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hu'
  rw [iIntegrand,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : (z*(u : ℂ)).re ≤ ‖z‖ := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg z) hu'
  simpa only [one_mul] using mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le zero_le_one

lemma hasDerivAt_iIntegrand (k : ℕ) (ν z : ℂ) (u : ℝ) :
    HasDerivAt (fun z => iIntegrand k ν z u) (iIntegrand (k+1) ν z u) z := by
  have h := (((hasDerivAt_id z).mul_const (u : ℂ)).cexp.const_mul ((u : ℂ)^k)).mul_const (BesselJ.weight ν u)
  have h2 : HasDerivAt (fun z => iIntegrand k ν z u) _ z := h
  refine h2.congr_deriv ?_
  simp only [iIntegrand,pow_succ,id_eq,one_mul]
  ring

lemma hasDerivAt_iIntegral (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (z : ℂ) :
    HasDerivAt (iIntegral k ν) (iIntegral (k+1) ν z) z := by
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ w ∈ ball z 1,
      ‖iIntegrand (k+1) ν w u‖ ≤ Real.exp (‖z‖+1)*‖BesselJ.weight ν u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro w hw
    have hh : ‖w‖ ≤ ‖z‖+1 := (norm_le_norm_sub_add w z).trans (by
      have hd : ‖w-z‖ < 1 := by simpa only [mem_ball,dist_eq_norm] using hw
      linarith)
    exact (norm_iIntegrand_le (k+1) ν w hu).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (norm_nonneg _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (by norm_num))
    (Eventually.of_forall fun w => (integrable_iIntegrand k hν w).aestronglyMeasurable)
    (integrable_iIntegrand k hν z) (integrable_iIntegrand (k+1) hν z).aestronglyMeasurable
    hb ((BesselJ.integrable_weight hν).norm.const_mul _)
    (Eventually.of_forall fun u w _ => hasDerivAt_iIntegrand k ν w u)).2

lemma differentiableAt_besseli {ν z : ℂ} (hν : -(1/2 : ℝ) < ν.re) (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (besseli ν) z := by
  have hz2 : z/2 ∈ slitPlane := by
    simp only [Complex.mem_slitPlane_iff] at hz ⊢
    rcases hz with h | h
    · left; simpa using (half_pos h)
    · right; simpa using (div_ne_zero h (by norm_num : (2 : ℝ) ≠ 0))
  exact (((differentiableAt_id.div_const (2 : ℂ)).cpow_const hz2).div_const _).mul
    (hasDerivAt_iIntegral 0 hν z).differentiableAt

/-- Analytic continuation of the proven real-argument K/I connection, with actual integral definitions. -/
lemma connection {ν z : ℂ} (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) (hz : 0 < z.re) :
    2*Complex.sin ((Real.pi : ℂ)*ν)*besselk ν z =
      (Real.pi : ℂ)*(besseli (-ν) z-besseli ν z) := by
  let S : Set ℂ := {w | 0 < w.re}
  have hopen : IsOpen S := isOpen_lt continuous_const continuous_re
  have hconv : Convex ℝ S := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hk : AnalyticOnNhd ℂ (fun w => 2*Complex.sin ((Real.pi : ℂ)*ν)*besselk ν w) S :=
    (show DifferentiableOn ℂ _ S from fun w hw =>
      ((hasDerivAt_besselk ν hw).differentiableAt.const_mul _).differentiableWithinAt).analyticOnNhd hopen
  have hi : AnalyticOnNhd ℂ (fun w => (Real.pi : ℂ)*(besseli (-ν) w-besseli ν w)) S :=
    (show DifferentiableOn ℂ _ S from fun w hw =>
      (((differentiableAt_besseli (by simp; linarith) (Or.inl hw)).sub
        (differentiableAt_besseli hν (Or.inl hw))).const_mul _).differentiableWithinAt).analyticOnNhd hopen
  apply hk.eqOn_of_preconnected_of_mem_closure hi hconv.isPreconnected (z₀ := (1 : ℂ)) (by simp [S]) _ hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((1+ε/2 : ℝ) : ℂ),⟨?_,?_⟩,?_⟩
  · simp only [Set.mem_ofPred_eq,besselk_real,besseli_real]
    exact BesselIKConnection.connection hν hν' (by linarith)
  · simp only [Set.mem_singleton_iff]
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at hh
    linarith
  · rw [← Complex.ofReal_one,Complex.isometry_ofReal.dist_eq]
    rw [Real.dist_eq,show 1-(1+ε/2) = -(ε/2) by ring,abs_neg,abs_of_pos (by positivity : 0 < ε/2)]
    linarith

/-- This multiplied form includes t=0, avoiding a spurious division by sinh(pi*t). -/
lemma imaginary_connection (t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselk (I*(2*t : ℝ)) z*(Real.sinh (Real.pi*t) : ℂ) =
      (Real.pi : ℂ)/(4*I) *
        ((besseli (-(I*(2*t : ℝ))) z-besseli (I*(2*t : ℝ)) z)/(Real.cosh (Real.pi*t) : ℂ)) := by
  have h := connection (ν := I*(2*t : ℝ)) (by simp) (by simp) hz
  have hs : Complex.sin ((Real.pi : ℂ)*(I*(2*t : ℝ))) =
      2*I*(Real.sinh (Real.pi*t) : ℂ)*(Real.cosh (Real.pi*t) : ℂ) := by
    rw [show (Real.pi : ℂ)*(I*(2*t : ℝ)) = ((2*(Real.pi*t) : ℝ) : ℂ)*I by push_cast; ring,
      Complex.sin_mul_I,← Complex.ofReal_sinh,Real.sinh_two_mul]
    push_cast
    ring
  rw [hs] at h
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero) hc)).mpr
  linear_combination h

lemma iIntegral_even (ν z : ℂ) : iIntegral 0 ν (-z) = iIntegral 0 ν z := by
  have he (u : ℝ) : iIntegrand 0 ν (-z) u = iIntegrand 0 ν z (-u) := by
    simp [iIntegrand,BesselJ.weight]
  have h := intervalIntegral.integral_comp_neg (iIntegrand 0 ν z) (a := -1) (b := 1)
  simp only [neg_neg,intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at h
  simpa only [iIntegral,← he] using h

lemma iIntegral_imaginary (ν : ℂ) (x : ℝ) : iIntegral 0 ν (I*(x : ℂ)) = BesselJ.poissonIntegral ν x := by
  simp only [iIntegral,iIntegrand,pow_zero,one_mul,BesselJ.poissonIntegral,BesselJ.integrand]

lemma cpow_real_mul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (ν : ℂ) :
    ((r : ℂ)*w)^ν = Complex.exp (Complex.log w*ν)*(r : ℂ)^ν := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hw),Complex.log_ofReal_mul hr hw,
    Complex.cpow_def_of_ne_zero hr',← Complex.ofReal_log hr.le,add_mul,Complex.exp_add]
  ring

lemma besseli_imaginary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besseli ν (I*(x : ℂ)) = Complex.exp (((Real.pi : ℂ)/2*I)*ν)*BesselJ.J ν x := by
  have he : I*(x : ℂ)/2 = ((x/2 : ℝ) : ℂ)*I := by push_cast; ring
  rw [besseli,he,cpow_real_mul (by positivity) Complex.I_ne_zero,Complex.log_I,iIntegral_imaginary]
  unfold BesselJ.J
  ring

lemma besseli_neg_imaginary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besseli ν (-(I*(x : ℂ))) = Complex.exp ((-((Real.pi : ℂ)/2)*I)*ν)*BesselJ.J ν x := by
  have he : -(I*(x : ℂ))/2 = ((x/2 : ℝ) : ℂ)*(-I) := by push_cast; ring
  rw [besseli,he,cpow_real_mul (by positivity) (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_neg_I,iIntegral_even,iIntegral_imaginary]
  unfold BesselJ.J
  ring

lemma imaginary_mem_slitPlane {x : ℝ} (hx : 0 < x) : I*(x : ℂ) ∈ slitPlane := by
  right
  simpa using hx.ne'

lemma neg_imaginary_mem_slitPlane {x : ℝ} (hx : 0 < x) : -(I*(x : ℂ)) ∈ slitPlane := by
  right
  simpa using hx.ne'

/-- The regularized K integral is a genuine absolutely convergent half-line cosine integral. -/
lemma besselk_cosine (t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselk (I*(t : ℂ)) z =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-z*Complex.cosh (u : ℂ))*(Real.cos (t*u) : ℂ) := by
  let f := kIntegrand (I*(t : ℂ)) z
  have hi : Integrable f := integrable_kIntegrand _ hz
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at hn
  have hs := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
  change (∫ u in Ioi (0 : ℝ), f u)+(∫ u in (Ioi (0 : ℝ))ᶜ, f u) = ∫ u : ℝ, f u at hs
  rw [compl_Ioi,← hn] at hs
  rw [besselk,← hs,← integral_add hi.integrableOn hi.comp_neg.integrableOn,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp [f,kIntegrand]
  simp only [Complex.ofReal_neg,Complex.cosh_neg,Complex.ofReal_cos,Complex.cos]
  rw [show -z*Complex.cosh (u : ℂ)+I*(t : ℂ)*(u : ℂ) =
    (-z*Complex.cosh (u : ℂ))+((t*u : ℝ) : ℂ)*I by push_cast; ring,
    show -z*Complex.cosh (u : ℂ)+I*(t : ℂ)*-(u : ℂ) =
    (-z*Complex.cosh (u : ℂ))-((t*u : ℝ) : ℂ)*I by push_cast; ring,
    Complex.exp_add,Complex.exp_sub]
  simp only [neg_mul,Complex.exp_neg]
  ring

lemma integrable_exponential_cosine (t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun u : ℝ => Complex.exp (-z*Complex.cosh (u : ℂ))*(Real.cos (t*u) : ℂ)) := by
  apply (integrable_kIntegrand 0 hz).norm.mono' (by fun_prop)
  exact Eventually.of_forall fun u => by
    simp only [kIntegrand,zero_mul,add_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

def regularizedCosh (η x t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u)*Real.cos (2*t*u) : ℝ) : ℂ)

lemma exponential_cosine_average (a b : ℝ) :
    (1/2 : ℂ)*(Complex.exp (-((a : ℂ)+I*(b : ℂ)))+Complex.exp (-((a : ℂ)-I*(b : ℂ)))) =
      ((Real.exp (-a)*Real.cos b : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_cos,Complex.cos]
  rw [show -((a : ℂ)+I*(b : ℂ)) = -(a : ℂ)+(-(b : ℂ)*I) by ring,
    show -((a : ℂ)-I*(b : ℂ)) = -(a : ℂ)+((b : ℂ)*I) by ring,
    Complex.exp_add,Complex.exp_add]
  push_cast
  ring

lemma regularizedCosh_eq (η x t : ℝ) (hη : 0 < η) :
    regularizedCosh η x t = (1/2 : ℂ)*
      (besselk (I*(2*t : ℝ)) ((η : ℂ)+I*(x : ℂ))+
        besselk (I*(2*t : ℝ)) ((η : ℂ)-I*(x : ℂ))) := by
  have hp : 0 < ((η : ℂ)+I*(x : ℂ)).re := by simpa using hη
  have hm : 0 < ((η : ℂ)-I*(x : ℂ)).re := by simpa using hη
  rw [besselk_cosine (2*t) hp,besselk_cosine (2*t) hm,
    ← integral_add (integrable_exponential_cosine (2*t) hp).integrableOn
      (integrable_exponential_cosine (2*t) hm).integrableOn,← integral_const_mul]
  unfold regularizedCosh
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  have h := exponential_cosine_average (η*Real.cosh u) (x*Real.cosh u)
  simp only [Complex.ofReal_mul,Complex.ofReal_cosh] at h
  have he1 : -((η : ℂ)+I*(x : ℂ))*Complex.cosh (u : ℂ) =
      -((η : ℂ)*Complex.cosh (u : ℂ)+I*((x : ℂ)*Complex.cosh (u : ℂ))) := by ring
  have he2 : -((η : ℂ)-I*(x : ℂ))*Complex.cosh (u : ℂ) =
      -((η : ℂ)*Complex.cosh (u : ℂ)-I*((x : ℂ)*Complex.cosh (u : ℂ))) := by ring
  rw [he1,he2]
  calc
    _ = ((1/2 : ℂ)*(Complex.exp (-((η : ℂ)*Complex.cosh (u : ℂ)+I*((x : ℂ)*Complex.cosh (u : ℂ))))+
        Complex.exp (-((η : ℂ)*Complex.cosh (u : ℂ)-I*((x : ℂ)*Complex.cosh (u : ℂ)))))) * (Real.cos (2*t*u) : ℂ) := by rw [h]; simp only [Complex.ofReal_mul,neg_mul]
    _ = _ := by ring

/-- Cancellation is performed before any limit, and this identity is also valid at t=0. -/
lemma regularizedCosh_tanh (η x t : ℝ) (hη : 0 < η) :
    regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ) =
      (Real.pi : ℂ)/(8*I*(Real.cosh (Real.pi*t) : ℂ)^2)*
        (besseli (-(I*(2*t : ℝ))) ((η : ℂ)+I*(x : ℂ))-
          besseli (I*(2*t : ℝ)) ((η : ℂ)+I*(x : ℂ))+
          (besseli (-(I*(2*t : ℝ))) ((η : ℂ)-I*(x : ℂ))-
          besseli (I*(2*t : ℝ)) ((η : ℂ)-I*(x : ℂ)))) := by
  have hp := imaginary_connection t (z := (η : ℂ)+I*(x : ℂ)) (by simpa using hη)
  have hm := imaginary_connection t (z := (η : ℂ)-I*(x : ℂ)) (by simpa using hη)
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  rw [regularizedCosh_eq η x t hη,Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div]
  calc
    _ = (1/(2*(Real.cosh (Real.pi*t) : ℂ)))*
        (besselk (I*(2*t : ℝ)) ((η : ℂ)+I*(x : ℂ))*(Real.sinh (Real.pi*t) : ℂ)+
        besselk (I*(2*t : ℝ)) ((η : ℂ)-I*(x : ℂ))*(Real.sinh (Real.pi*t) : ℂ)) := by ring
    _ = _ := by rw [hp,hm]; field_simp; ring

lemma boundary_besseli_sum (t : ℝ) {x : ℝ} (hx : 0 < x) :
    besseli (-(I*(2*t : ℝ))) (I*(x : ℂ))-besseli (I*(2*t : ℝ)) (I*(x : ℂ))+
      (besseli (-(I*(2*t : ℝ))) (-(I*(x : ℂ)))-besseli (I*(2*t : ℝ)) (-(I*(x : ℂ)))) =
      2*(Real.cosh (Real.pi*t) : ℂ)*(BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x) := by
  rw [besseli_imaginary _ hx,besseli_imaginary _ hx,besseli_neg_imaginary _ hx,besseli_neg_imaginary _ hx,
    Complex.ofReal_cosh,Complex.cosh]
  have he : ((Real.pi : ℂ)/2*I)*(I*(2*t : ℝ)) = -((Real.pi*t : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [mul_neg,neg_mul,he,neg_neg]
  ring

/-- Abel limit of the multiplied spectral kernel, with its exact sign and normalization. -/
lemma tendsto_regularizedCosh_tanh (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun η : ℝ => regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
        (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x))) := by
  let H : ℝ → ℂ := fun η => (Real.pi : ℂ)/(8*I*(Real.cosh (Real.pi*t) : ℂ)^2)*
    (besseli (-(I*(2*t : ℝ))) ((η : ℂ)+I*(x : ℂ))-besseli (I*(2*t : ℝ)) ((η : ℂ)+I*(x : ℂ))+
      (besseli (-(I*(2*t : ℝ))) ((η : ℂ)-I*(x : ℂ))-besseli (I*(2*t : ℝ)) ((η : ℂ)-I*(x : ℂ))))
  have hp (ν : ℂ) (hν : -(1/2 : ℝ) < ν.re) :
      ContinuousAt (fun η : ℝ => besseli ν ((η : ℂ)+I*(x : ℂ))) 0 := by
    apply ContinuousAt.comp (g := besseli ν) (f := fun η : ℝ => (η : ℂ)+I*(x : ℂ)) (x := 0)
    · simpa only [Complex.ofReal_zero,zero_add] using
        (differentiableAt_besseli hν (imaginary_mem_slitPlane hx)).continuousAt
    · fun_prop
  have hm (ν : ℂ) (hν : -(1/2 : ℝ) < ν.re) :
      ContinuousAt (fun η : ℝ => besseli ν ((η : ℂ)-I*(x : ℂ))) 0 := by
    apply ContinuousAt.comp (g := besseli ν) (f := fun η : ℝ => (η : ℂ)-I*(x : ℂ)) (x := 0)
    · simpa only [Complex.ofReal_zero,zero_sub] using
        (differentiableAt_besseli hν (neg_imaginary_mem_slitPlane hx)).continuousAt
    · fun_prop
  have hH : ContinuousAt H 0 := continuousAt_const.mul
    (((hp _ (by simp)).sub (hp _ (by simp))).add ((hm _ (by simp)).sub (hm _ (by simp))))
  have he : H 0 = (Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
      (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x) := by
    simp only [H,Complex.ofReal_zero,zero_add,zero_sub,boundary_besseli_sum t hx]
    have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
    field_simp
    ring
  rw [← he]
  apply (hH.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (regularizedCosh_tanh η x t hη).symm

lemma norm_iIntegral_imaginary_le (τ : ℝ) (z : ℂ) :
    ‖iIntegral 0 (I*(τ : ℂ)) z‖ ≤ Real.pi*Real.exp ‖z‖ := by
  have hi := (BesselJ.integrable_weight_norm (ν := 0) (by norm_num)).const_mul (Real.exp ‖z‖)
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖iIntegrand 0 (I*(τ : ℂ)) z u‖ ≤ Real.exp ‖z‖*(1-u^2)^(-(1/2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply (norm_iIntegrand_le 0 (I*(τ : ℂ)) z hu).trans_eq
    rw [BesselJ.norm_weight _ hu]
    simp
  simp only [Complex.zero_re,zero_sub] at hi
  have h := norm_integral_le_of_norm_le hi hb
  rw [integral_const_mul,BesselJ.integral_weight_half] at h
  simpa only [iIntegral,mul_comm] using h

lemma norm_cpow_imaginary_le (τ : ℝ) (z : ℂ) : ‖z^(I*(τ : ℂ))‖ ≤ Real.exp (Real.pi*|τ|) := by
  have h := Complex.norm_cpow_le z (I*(τ : ℂ))
  simp only [mul_re,I_re,ofReal_re,I_im,ofReal_im,mul_zero,one_mul,zero_mul,sub_zero,Real.rpow_zero,
    mul_im,zero_add,one_div,← Real.exp_neg] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hh : -(Complex.arg z*τ) ≤ Real.pi*|τ| := by
    calc
      _ ≤ |Complex.arg z*τ| := neg_le_abs _
      _ = |Complex.arg z| * |τ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg τ)
  exact hh

lemma norm_besseli_imaginary_le (τ : ℝ) (z : ℂ) :
    ‖besseli (I*(τ : ℂ)) z‖ ≤ Real.exp (2*Real.pi*|τ|+‖z‖) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc : 0 < Real.sqrt (Real.cosh (Real.pi*τ)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hΓ : ‖Complex.Gamma (I*(τ : ℂ)+1/2)‖ = Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*τ)) := by
    rw [add_comm]
    exact BesselJ.norm_Gamma_half_imaginary τ
  have hcosh : Real.sqrt (Real.cosh (Real.pi*τ)) ≤ Real.exp (Real.pi*|τ|) := by
    have hl : 1 ≤ Real.cosh (Real.pi*τ) := Real.one_le_cosh _
    have hs : Real.sqrt (Real.cosh (Real.pi*τ)) ≤ Real.cosh (Real.pi*τ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨(Real.cosh_pos _).le,by nlinarith⟩
    apply hs.trans
    have h := BesselK.cosh_le_exp_abs (Real.pi*τ)
    simpa only [abs_mul,abs_of_pos Real.pi_pos] using h
  rw [besseli,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpi,hΓ]
  calc
    _ ≤ (Real.exp (Real.pi*|τ|)/(Real.sqrt Real.pi*(Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*τ)))))*
        (Real.pi*Real.exp ‖z‖) := by
      exact mul_le_mul (div_le_div_of_nonneg_right (norm_cpow_imaginary_le τ (z/2)) (by positivity))
        (norm_iIntegral_imaginary_le τ z) (norm_nonneg _) (by positivity)
    _ = Real.exp (Real.pi*|τ|)*Real.sqrt (Real.cosh (Real.pi*τ))*Real.exp ‖z‖ := by
      field_simp
      rw [Real.sq_sqrt Real.pi_pos.le]
    _ ≤ Real.exp (Real.pi*|τ|)*Real.exp (Real.pi*|τ|)*Real.exp ‖z‖ := by gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end DirichletWeylBound.BesselSpectralComplex
