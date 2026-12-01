module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianExponentialBound
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactGaussianPairing
open Complex Set MeasureTheory CompactSmoothL2Tests GaussianMellinKernel

lemma integrable_product {F : ℝ→ℂ} (hF : Continuous F) {C b : ℝ} {N : ℕ}
    (_hC : 0≤C) (hbound : ∀t,‖F t‖≤C*((1+|t|)^N*Real.exp (b*|t|)))
    {ε : ℝ} (hε : 0<ε) (a : space) :
    Integrable (fun p : ℝ × ℝ=>a.val p.1*kernel ε p.1 ((1/2:ℂ)+(p.2:ℂ)*I)*F p.2) := by
  obtain ⟨R,hR⟩ := (compact a).exists_bound_of_continuousOn continuous_id.continuousOn
  let R' := max R 0
  let D := Real.exp (R'^2/(4*ε))
  have ha : Integrable (fun v : ℝ=>‖a.val v‖) :=
    ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm
  have hg : Integrable (fun t : ℝ=>(1+|t|)^N*Real.exp (b*|t|)*Real.exp (-t^2/(8*ε))) := by
    convert GaussianExponentialBound.integrable_weight (by positivity : 0<1/(8*ε)) b N using 1
    ext t;congr 2;ring
  have hca := (smooth a).continuous
  have hc : Continuous (fun p : ℝ × ℝ=>a.val p.1*kernel ε p.1 ((1/2:ℂ)+(p.2:ℂ)*I)*F p.2) := by
    unfold kernel;fun_prop
  apply ((ha.mul_const (D*C)).mul_prod hg).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_mul,norm_mul]
  by_cases hv : p.1∈tsupport a.val
  · have hvR : |p.1|≤R' := (hR p.1 hv).trans (le_max_left _ _)
    have hk := GaussianMellinKernel.strip_bound hε (le_max_right R 0) (le_refl (0:ℝ)) hvR
      (s:=(1/2:ℂ)+(p.2:ℂ)*I) (by simp)
    have hk' : ‖kernel ε p.1 ((1/2:ℂ)+(p.2:ℂ)*I)‖≤D*Real.exp (-p.2^2/(8*ε)) := by
      simpa [D] using hk
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hk' (norm_nonneg _)) (hbound p.2)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [image_eq_zero_of_notMem_tsupport hv,norm_zero,zero_mul,zero_mul,zero_mul,zero_mul]

lemma kernel_rescale {c : ℝ} (hc : 0<c) (v u : ℝ) :
    kernel (c^2) v ((1/2:ℂ)+((v+2*c*u:ℝ):ℂ)*I)=(Real.exp (-u^2):ℂ) := by
  rw [kernel,Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  ring_nf
  simp [Complex.I_sq]

lemma integral_rescale {c : ℝ} (hc : 0<c) (F : ℝ→ℂ) (v : ℝ) :
    (∫t : ℝ,kernel (c^2) v ((1/2:ℂ)+(t:ℂ)*I)*F t)=
      ((2*c:ℝ):ℂ)*∫u : ℝ,(Real.exp (-u^2):ℂ)*F (v+2*c*u) := by
  let f : ℝ→ℂ := fun t=>kernel (c^2) v ((1/2:ℂ)+(t:ℂ)*I)*F t
  have he (u : ℝ) : f (2*c*u+v)=(Real.exp (-u^2):ℂ)*F (v+2*c*u) := by
    dsimp [f];rw [add_comm (2*c*u) v,kernel_rescale hc]
  have h := Measure.integral_comp_mul_left (fun t : ℝ=>f (t+v)) (2*c)
  simp only [he,integral_add_right_eq_self,abs_of_pos (inv_pos.mpr (by positivity : 0<2*c)),
    Complex.real_smul] at h
  rw [h,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (by positivity : (2*c:ℝ)≠0),Complex.ofReal_one,one_mul]

lemma normal_rescale {c : ℝ} (hc : 0<c) :
    normal (c^2)*(2*c)=(Real.sqrt Real.pi)⁻¹ := by
  have hs : Real.sqrt (4*Real.pi*c^2)=2*c*Real.sqrt Real.pi := by
    rw [show 4*Real.pi*c^2=(2*c)^2*Real.pi by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0<2*c)]
  have h := GaussianMellinInversion.normal_sqrt (sq_pos_of_pos hc)
  rw [hs,←mul_assoc] at h
  apply (eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mpr at h
  simpa only [one_div] using h

/-- Actual absolute Fubini and an affine change of variables for the original Mellin convolution. -/
lemma integral_value {F : ℝ→ℂ} (hF : Continuous F) {C b : ℝ} {N : ℕ}
    (hC : 0≤C) (hbound : ∀t,‖F t‖≤C*((1+|t|)^N*Real.exp (b*|t|)))
    {c : ℝ} (hc : 0<c) (a : space) :
    (∫t : ℝ,CompactGaussianMellin.value (c^2) a ((1/2:ℂ)+(t:ℂ)*I)*F t)=
      ((Real.sqrt Real.pi)⁻¹:ℂ)*∫v : ℝ,∫u : ℝ,a.val v*(Real.exp (-u^2):ℂ)*F (v+2*c*u) := by
  calc
    _=(normal (c^2):ℂ)*∫t : ℝ,∫v : ℝ,a.val v*kernel (c^2) v ((1/2:ℂ)+(t:ℂ)*I)*F t := by
      unfold CompactGaussianMellin.value
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [integral_mul_const];ring
    _=(normal (c^2):ℂ)*∫v : ℝ,∫t : ℝ,a.val v*kernel (c^2) v ((1/2:ℂ)+(t:ℂ)*I)*F t := by
      exact congrArg (fun x : ℂ=>(normal (c^2):ℂ)*x)
        (integral_integral_swap (integrable_product hF hC hbound (sq_pos_of_pos hc) a)).symm
    _=(normal (c^2):ℂ)*(((2*c:ℝ):ℂ)*∫v : ℝ,∫u : ℝ,a.val v*(Real.exp (-u^2):ℂ)*F (v+2*c*u)) := by
      congr 1
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      simp_rw [mul_assoc]
      rw [integral_const_mul,integral_const_mul,integral_rescale hc]
      ring_nf
    _=_ := by rw [←mul_assoc,←Complex.ofReal_mul,normal_rescale hc,Complex.ofReal_inv]

end DirichletWeylBound.CompactGaussianPairing
