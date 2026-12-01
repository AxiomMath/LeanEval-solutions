module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldKernelBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldSpatialProduct
open Complex MeasureTheory Set MacdonaldProductCoordinates MacdonaldKernelBounds
open KLHilbertMeasures PositiveWeightedL2Core

lemma integrable (b : Positive) {d : ℝ} (hd : 0<d) (t : ℝ) :
    Integrable (fun a : Positive => (weight a b d:ℂ)*BesselK.K (I*t) a) spatial := by
  rw [integrable_spatial (fun a : ℝ => (weight a b d:ℂ)*BesselK.K (I*t) a)]
  have hi := MacdonaldProduct.integrable b.property hd t
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [weight_rotate a b d]
  simp only [spatialWeight,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  ring

/-- The true product formula in the exact spatial KL measure. -/
theorem integral (b : Positive) {d : ℝ} (hd : 0<d) (t : ℝ) :
    (∫a : Positive,(weight a b d:ℂ)*BesselK.K (I*t) a ∂spatial)=
      2*(BesselK.K (I*t) b*BesselK.K (I*t) d) := by
  rw [integral_spatial (fun a : ℝ => (weight a b d:ℂ)*BesselK.K (I*t) a)]
  have he : (∫a : ℝ in Ioi 0,spatialWeight a • ((weight a b d:ℂ)*BesselK.K (I*t) a))=
      ∫a : ℝ in Ioi 0,(weight b d a:ℂ)*BesselK.K (I*t) a/(a:ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    rw [weight_rotate a b d]
    simp only [spatialWeight,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
    ring
  rw [he,MacdonaldProduct.integral b.property hd t]
  ring

lemma zero_eq_norm (a : Positive) : BesselK.K 0 a=(‖BesselK.K 0 a‖:ℂ) := by
  rw [KLSpatialKernel.norm_zero_order a.property,KLSpatialKernel.zero_order a.property]

lemma integrable_norm_zero (b : Positive) {d : ℝ} (hd : 0<d) :
    Integrable (fun a : Positive => weight a b d*‖BesselK.K 0 a‖) spatial := by
  simpa only [Complex.ofReal_zero,mul_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (weight_pos _ _ _)] using (integrable b hd 0).norm

lemma integral_norm_zero (b : Positive) {d : ℝ} (hd : 0<d) :
    (∫a : Positive,weight a b d*‖BesselK.K 0 a‖ ∂spatial)=
      2*(‖BesselK.K 0 b‖*‖BesselK.K 0 d‖) := by
  have he := integral b hd 0
  simp only [Complex.ofReal_zero,mul_zero] at he
  have hne : BesselK.K 0 d=(‖BesselK.K 0 d‖:ℂ) := zero_eq_norm ⟨d,hd⟩
  have hk (a : Positive) : (weight a b d:ℂ)*BesselK.K 0 a=
      ((weight a b d*‖BesselK.K 0 a‖:ℝ):ℂ) := by
    conv_lhs => rw [zero_eq_norm a]
    rw [Complex.ofReal_mul]
  simp_rw [hk] at he
  have hc : (∫a : Positive,((weight a b d*‖BesselK.K 0 a‖:ℝ):ℂ) ∂spatial)=
      ((∫a : Positive,weight a b d*‖BesselK.K 0 a‖ ∂spatial : ℝ):ℂ) := by
    simpa only [Complex.ofRealLI_apply] using Complex.ofRealLI.integral_comp_comm
      (μ := spatial) (fun a : Positive => weight a b d*‖BesselK.K 0 a‖)
  rw [hc,zero_eq_norm b,hne] at he
  exact_mod_cast he

end DirichletWeylBound.MacdonaldSpatialProduct
