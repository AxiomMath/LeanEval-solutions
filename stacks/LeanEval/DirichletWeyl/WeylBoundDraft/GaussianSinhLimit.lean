module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianLaplaceCosine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianCosineIntegration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianSinhLimit
open Real MeasureTheory Set Filter GaussianLaplaceCosine
open scoped Topology

def angular (p θ t u : ℝ) : ℝ :=
  value p (Real.cos θ*Real.cosh u) (Real.sin θ*Real.sinh u)*Real.cos (2*t*u)
def boundary (p t u : ℝ) : ℝ :=
  (Real.sqrt (Real.pi/p)/2)*Real.exp (-(Real.sinh u)^2/(4*p))*Real.cos (2*t*u)
def majorant (p u : ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun _ => Real.sqrt (Real.pi/p)/2) u+
    (Ioi (1:ℝ)).indicator (fun u => 4/u^2) u

lemma integrable_majorant (p : ℝ) : Integrable (majorant p) := by
  have h1 : IntegrableOn (fun _ : ℝ => Real.sqrt (Real.pi/p)/2) (Ioc 0 1) :=
    integrableOn_const (by simp)
  have h2 : IntegrableOn (fun u : ℝ => 4/u^2) (Ioi 1) := by
    apply IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) (c:=1) (by norm_num)).const_mul 4) _ measurableSet_Ioi
    intro u hu
    dsimp only
    have hu' : 1<u := hu
    rw [Real.rpow_neg (by linarith : 0≤u)]
    norm_num [Real.rpow_two,div_eq_mul_inv]
  exact (h1.integrable_indicator measurableSet_Ioc).add (h2.integrable_indicator measurableSet_Ioi)

lemma sinh_quadratic {u : ℝ} (hu : 0≤u) : u^2/2≤Real.sinh u := by
  have hc : 1+u^2/2≤Real.cosh u := by
    have hh := Summable.sum_le_tsum (Finset.range 2)
      (fun n _ => show 0≤u^(2*n)/((2*n).factorial:ℝ) by positivity)
      (Real.hasSum_cosh u).summable
    rw [←Real.cosh_eq_tsum] at hh
    simpa [Finset.sum_range_succ] using hh
  have he : Real.exp (-u)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq] at hc
  rw [Real.sinh_eq]
  linarith
lemma sin_lower {θ : ℝ} (hθ : Real.pi/6≤θ) (hθ' : θ≤Real.pi/2) : 1/2≤Real.sin θ := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=Real.pi/6) (by linarith [Real.pi_pos]) hθ' hθ
  simpa only [Real.sin_pi_div_six] using h

lemma measurable_angular (p θ t : ℝ) : Measurable (angular p θ t) := by
  have hm : Continuous (fun z : ℝ×ℝ => amplitude p (Real.cos θ*Real.cosh z.1) z.2*
      Real.cos ((Real.sin θ*Real.sinh z.1)*z.2)) := by unfold amplitude;fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.mul (by fun_prop)

/-- The integration-by-parts bound gives an integrable u majorant uniform at the rotation edge. -/
lemma norm_angular_le {p θ u : ℝ} (hp : 0<p) (hθ : Real.pi/6≤θ) (hθ' : θ≤Real.pi/2)
    (hu : 0<u) (t : ℝ) : ‖angular p θ t u‖≤majorant p u := by
  have hθ0 : 0≤θ := (by positivity : (0:ℝ)≤Real.pi/6).trans hθ
  have hc : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hθ'⟩
  have ha : 0≤Real.cos θ*Real.cosh u := mul_nonneg hc (Real.cosh_pos _).le
  have hsin := sin_lower hθ hθ'
  have hsinh := Real.sinh_pos_iff.mpr hu
  have hb : 0<Real.sin θ*Real.sinh u := mul_pos (by linarith) hsinh
  have hn : ‖angular p θ t u‖≤|value p (Real.cos θ*Real.cosh u) (Real.sin θ*Real.sinh u)| := by
    rw [angular,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  by_cases hu1 : u≤1
  · have hu0 : u∈Ioc (0:ℝ) 1 := ⟨hu,hu1⟩
    have hu' : u∉Ioi (1:ℝ) := by simpa using hu1
    rw [majorant,indicator_of_mem hu0,indicator_of_notMem hu',add_zero]
    exact hn.trans (abs_value_le_gaussian hp ha _)
  · have hu1' : 1<u := lt_of_not_ge hu1
    have hu0 : u∉Ioc (0:ℝ) 1 := by simp [hu1]
    rw [majorant,indicator_of_notMem hu0,indicator_of_mem (show u∈Ioi (1:ℝ) from hu1'),zero_add]
    apply hn.trans ((abs_value_le_inv hp ha hb).trans ?_)
    apply (div_le_div_iff₀ hb (sq_pos_of_pos hu)).mpr
    have hl := sinh_quadratic hu.le
    have hm := mul_le_mul_of_nonneg_right hsin hsinh.le
    nlinarith

lemma tendsto_value {p : ℝ} (hp : 0<p) (u : ℝ) :
    Tendsto (fun θ : ℝ => value p (Real.cos θ*Real.cosh u) (Real.sin θ*Real.sinh u))
      (𝓝[<] (Real.pi/2))
      (𝓝 ((Real.sqrt (Real.pi/p)/2)*Real.exp (-(Real.sinh u)^2/(4*p)))) := by
  have he : ∀ᶠθ : ℝ in 𝓝[<] (Real.pi/2),0≤Real.cos θ*Real.cosh u := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by positivity : (0:ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hθ.le⟩) (Real.cosh_pos _).le
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=𝓝[<] (Real.pi/2))
    (F:=fun θ x : ℝ => amplitude p (Real.cos θ*Real.cosh u) x*Real.cos ((Real.sin θ*Real.sinh u)*x))
    (f:=fun x : ℝ => Real.exp (-p*x^2)*Real.cos (Real.sinh u*x))
    (fun x : ℝ => Real.exp (-p*x^2))
  have hm : ∀ᶠθ : ℝ in 𝓝[<] (Real.pi/2),AEStronglyMeasurable
      (fun x : ℝ => amplitude p (Real.cos θ*Real.cosh u) x*Real.cos ((Real.sin θ*Real.sinh u)*x))
      (volume.restrict (Ioi 0)) := Eventually.of_forall (fun θ => by unfold amplitude;fun_prop)
  have hb : ∀ᶠθ : ℝ in 𝓝[<] (Real.pi/2),∀ᵐx : ℝ ∂volume.restrict (Ioi 0),
      ‖amplitude p (Real.cos θ*Real.cosh u) x*Real.cos ((Real.sin θ*Real.sinh u)*x)‖≤Real.exp (-p*x^2) := by
    filter_upwards [he] with θ hθ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amplitude_pos _ _ _)]
    exact (mul_le_of_le_one_right (amplitude_pos _ _ _).le (Real.abs_cos_le_one _)).trans (amplitude_le hθ hx.le p)
  have hl : ∀ᵐx : ℝ ∂volume.restrict (Ioi 0),Tendsto
      (fun θ : ℝ => amplitude p (Real.cos θ*Real.cosh u) x*Real.cos ((Real.sin θ*Real.sinh u)*x))
      (𝓝[<] (Real.pi/2)) (𝓝 (Real.exp (-p*x^2)*Real.cos (Real.sinh u*x))) := by
    apply ae_of_all
    intro x
    have hc : Continuous (fun θ : ℝ => amplitude p (Real.cos θ*Real.cosh u) x*Real.cos ((Real.sin θ*Real.sinh u)*x)) := by unfold amplitude;fun_prop
    simpa [amplitude] using (hc.tendsto (Real.pi/2)).mono_left nhdsWithin_le_nhds
  have ht := hh hm hb (integrable_exp_neg_mul_sq hp).integrableOn hl
  rw [GaussianCosineIntegration.integral_cosine_Ioi hp] at ht
  exact ht

/-- Dominated convergence after x integration resolves the boundary despite loss of absolute u
integrability in the raw undamped oscillatory kernel. -/
theorem tendsto_integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    Tendsto (fun θ : ℝ => ∫u : ℝ in Ioi 0,angular p θ t u) (𝓝[<] (Real.pi/2))
      (𝓝 (∫u : ℝ in Ioi 0,boundary p t u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => majorant p u)
  · exact Eventually.of_forall (fun θ => (measurable_angular p θ t).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show Real.pi/6<Real.pi/2 by linarith [Real.pi_pos])).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_angular_le hp hθ0.le hθ.le hu t
  · exact (integrable_majorant p).integrableOn
  · exact ae_of_all _ (fun u => (tendsto_value hp u).mul_const (Real.cos (2*t*u)))

end DirichletWeylBound.GaussianSinhLimit
