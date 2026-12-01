module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactGaussianMellin
open Complex Set MeasureTheory CompactSmoothL2Tests GaussianMellinKernel

/-- The exact entire Gaussian convolution of the original compact angular frequency amplitude. -/
def value (ε : ℝ) (a : space) (s : ℂ) : ℂ :=
  (normal ε:ℂ)*∫v : ℝ,a.val v*kernel ε v s

lemma integrable_integrand (ε : ℝ) (a : space) (s : ℂ) :
    Integrable (fun v : ℝ=>a.val v*kernel ε v s) := by
  apply ((smooth a).continuous.mul ((continuous_kernel ε).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
  exact (compact a).mul_right

lemma analytic_value (ε : ℝ) (a : space) : Differentiable ℂ (value ε a) := by
  have h : AnalyticOnNhd ℂ (fun s : ℂ=>∫v : ℝ,a.val v*kernel ε v s) univ := by
    apply ComplexIntegralHolomorphy.analyticOnNhd_integral _
      (fun s=>(integrable_integrand ε a s).aestronglyMeasurable) isOpen_univ
    · exact ae_of_all _ (fun v=>((differentiable_kernel ε v).const_mul (a.val v)).differentiableOn)
    · intro K hK _
      obtain ⟨C,hC⟩ := ((compact a).prod hK).exists_bound_of_continuousOn (continuous_kernel ε).continuousOn
      refine ⟨fun v : ℝ=>‖a.val v‖*max C 0,
        (((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm.mul_const _),?_⟩
      filter_upwards [] with v s hs
      rw [norm_mul]
      by_cases hv : v∈tsupport a.val
      · exact mul_le_mul_of_nonneg_left ((hC (v,s) ⟨hv,hs⟩).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hv,norm_zero,zero_mul,zero_mul]
  have hd : Differentiable ℂ (fun s : ℂ=>∫v : ℝ,a.val v*kernel ε v s) :=
    fun s=>(h s (mem_univ s)).differentiableAt
  exact hd.const_mul (normal ε:ℂ)

/-- Genuine Gaussian decay of the compact-frequency convolution on every fixed real strip. -/
lemma strip_bound {ε : ℝ} (hε : 0<ε) (a : space) {B : ℝ} (hB : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀s : ℂ,|s.re-1/2|≤B→
      ‖value ε a s‖≤C*Real.exp (-s.im^2/(8*ε)) := by
  obtain ⟨R,hR⟩ := (compact a).exists_bound_of_continuousOn continuous_id.continuousOn
  let R' := max R 0
  let D := Real.exp ((B^2+R'^2)/(4*ε))
  let A := ∫v : ℝ,‖a.val v‖
  have hA : 0≤A := integral_nonneg (fun _=>norm_nonneg _)
  have hD : 0≤D := (Real.exp_pos _).le
  have ha : Integrable (fun v : ℝ=>‖a.val v‖) :=
    ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm
  have hnormal : 0≤normal ε := (normal_pos hε).le
  refine ⟨normal ε*(A*D),by positivity,?_⟩
  intro s hs
  have hbound : ‖∫v : ℝ,a.val v*kernel ε v s‖≤A*(D*Real.exp (-s.im^2/(8*ε))) := by
    apply (norm_integral_le_of_norm_le (ha.mul_const (D*Real.exp (-s.im^2/(8*ε)))) ?_).trans_eq
      (by rw [integral_mul_const])
    filter_upwards [] with v
    rw [norm_mul]
    by_cases hv : v∈tsupport a.val
    · have hvR : |v|≤R' := (hR v hv).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (GaussianMellinKernel.strip_bound hε (le_max_right _ _) hB hvR hs) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hv,norm_zero,zero_mul,zero_mul]
  rw [value,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (normal_pos hε)]
  exact (mul_le_mul_of_nonneg_left hbound (normal_pos hε).le).trans_eq (by ring)

end DirichletWeylBound.CompactGaussianMellin
