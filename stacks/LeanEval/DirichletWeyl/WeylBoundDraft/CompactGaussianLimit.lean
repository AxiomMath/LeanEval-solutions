module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactGaussianLimit
open Complex Set MeasureTheory Filter CompactSmoothL2Tests SchwartzCompactCutoff
open scoped Topology

def integrand (a : space) (F : ℝ→ℂ) (c : ℝ) (p : ℝ × ℝ) : ℂ :=
  a.val p.1*(Real.exp (-p.2^2):ℂ)*F (p.1+2*c*p.2)

lemma continuous_integrand (a : space) {F : ℝ→ℂ} (hF : Continuous F) (c : ℝ) :
    Continuous (integrand a F c) := by
  have ha := (smooth a).continuous
  unfold integrand;fun_prop

lemma exists_majorant (a : space) {F : ℝ→ℂ} {C b : ℝ} {N : ℕ}
    (hC : 0≤C) (hb : 0≤b) (hF : ∀t,‖F t‖≤C*((1+|t|)^N*Real.exp (b*|t|))) :
    ∃A : ℝ × ℝ→ℝ,Integrable A ∧ ∀c : ℝ,0≤c→c≤1→∀p,‖integrand a F c p‖≤A p := by
  obtain ⟨R,hR⟩ := (compact a).exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨D,hD,hd⟩ := GaussianExponentialBound.shifted_bound hC hb (le_max_right R 0) hF
  refine ⟨fun p=>‖a.val p.1‖*D*Real.exp (-(1/2:ℝ)*p.2^2),?_,?_⟩
  · have ha : Integrable (fun v : ℝ=>‖a.val v‖) :=
      ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm
    exact (ha.mul_const D).mul_prod (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2))
  · intro c hc hc1 p
    rw [integrand,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_assoc]
    by_cases hv : p.1∈tsupport a.val
    · exact (mul_le_mul_of_nonneg_left (hd c p.1 p.2 hc hc1 ((hR p.1 hv).trans (le_max_left _ _)))
        (norm_nonneg _)).trans_eq (by ring)
    · simp only [image_eq_zero_of_notMem_tsupport hv,norm_zero,zero_mul]
      positivity

lemma integral_zero (a : space) {F : ℝ→ℂ} (_hF : Continuous F) :
    (∫p : ℝ × ℝ,integrand a F 0 p)=
      (Real.sqrt Real.pi:ℂ)*(∫v : ℝ,a.val v*F v) := by
  have he (p : ℝ × ℝ) : integrand a F 0 p=(a.val p.1*F p.1)*(Real.exp (-p.2^2):ℂ) := by
    simp only [integrand,mul_zero,zero_mul,add_zero];ring
  simp_rw [he]
  change (∫p : ℝ × ℝ,(a.val p.1*F p.1)*(Real.exp (-p.2^2):ℂ) ∂(volume.prod volume))=_
  rw [integral_prod_mul (fun v : ℝ=>a.val v*F v) (fun u : ℝ=>(Real.exp (-u^2):ℂ))]
  have hgauss : (∫u : ℝ,(Real.exp (-u^2):ℂ))=(Real.sqrt Real.pi:ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    simpa using integral_gaussian (1:ℝ)
  rw [hgauss,mul_comm]

/-- The true Gaussian Mellin approximations converge against every continuous exponentially growing test. -/
lemma tendsto_pairing (a : space) {F : ℝ→ℂ} (hF : Continuous F) {C b : ℝ} {N : ℕ}
    (hC : 0≤C) (hb : 0≤b) (hbound : ∀t,‖F t‖≤C*((1+|t|)^N*Real.exp (b*|t|))) :
    Tendsto (fun n : ℕ=>∫t : ℝ,
      CompactGaussianMellin.value (SchwartzGaussianConvergence.parameter n) a ((1/2:ℂ)+(t:ℂ)*I)*F t)
      atTop (𝓝 (∫t : ℝ,a.val t*F t)) := by
  obtain ⟨A,hA,hbA⟩ := exists_majorant a hC hb hbound
  have hpt : ∀ᵐ p : ℝ × ℝ,Tendsto (fun n : ℕ=>integrand a F (scale n) p) atTop
      (𝓝 (integrand a F 0 p)) := by
    filter_upwards [] with p
    have harg : Tendsto (fun n : ℕ=>p.1+2*scale n*p.2) atTop (𝓝 p.1) := by
      simpa using ((SchwartzGaussianConvergence.tendsto_scale.const_mul 2).mul_const p.2).const_add p.1
    have ht := (hF.continuousAt.tendsto.comp harg).const_mul (a.val p.1*(Real.exp (-p.2^2):ℂ))
    simpa only [integrand,mul_zero,zero_mul,add_zero,Function.comp_def] using ht
  have ht := tendsto_integral_of_dominated_convergence A
    (fun n=>(continuous_integrand a hF (scale n)).aestronglyMeasurable) hA
    (fun n=>ae_of_all _ (hbA (scale n) (scale_pos n).le (scale_le_one n))) hpt
  have he (n : ℕ) :
      (∫t : ℝ,CompactGaussianMellin.value (SchwartzGaussianConvergence.parameter n) a ((1/2:ℂ)+(t:ℂ)*I)*F t)=
      ((Real.sqrt Real.pi)⁻¹:ℂ)*(∫p : ℝ × ℝ,integrand a F (scale n) p) := by
    rw [SchwartzGaussianConvergence.parameter,CompactGaussianPairing.integral_value hF hC hbound (scale_pos n)]
    congr 1
    have hi : Integrable (integrand a F (scale n)) := hA.mono'
      (continuous_integrand a hF (scale n)).aestronglyMeasurable
      (ae_of_all _ (hbA (scale n) (scale_pos n).le (scale_le_one n)))
    exact (integral_prod _ hi).symm
  simp_rw [he]
  have hlim : ((Real.sqrt Real.pi)⁻¹:ℂ)*(∫p : ℝ × ℝ,integrand a F 0 p)=(∫t : ℝ,a.val t*F t) := by
    rw [integral_zero a hF,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'),one_mul]
  simpa only [hlim] using ht.const_mul ((Real.sqrt Real.pi)⁻¹:ℂ)

end DirichletWeylBound.CompactGaussianLimit
