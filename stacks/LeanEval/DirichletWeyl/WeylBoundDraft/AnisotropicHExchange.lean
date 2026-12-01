module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicHMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicHExchange
open Complex Real MeasureTheory Set ProductMellin GlobalHSeries AnisotropicHMellin

/-- Product measure retains the literal finite y interval; transverse Mellin variables remain unrestricted. -/
def measure (U : ℝ) : Measure (Space×ℝ) := volume.prod (volume.restrict (Icc (-U) U))

variable {q : ℕ} [NeZero q] (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (F : Amplitude) (σ : Fin 4 → ℝ) (U : ℝ)
    (hF : Integrable (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) (measure U))

include hL hF

lemma integrable_kernel : Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2) (measure U) := by
  have hc : Continuous (fun p : Space×ℝ => (q:ℂ)^(-(p.2:ℂ)*I)*MellinScaling.factor L (verticalLine σ p.1)) := by
    unfold MellinScaling.factor verticalLine
    fun_prop
  have hmeas : AEStronglyMeasurable (fun p : Space×ℝ => F (verticalLine σ p.1) p.2*
      ((q:ℂ)^(-(p.2:ℂ)*I)*MellinScaling.factor L (verticalLine σ p.1))) (measure U) :=
    hF.aestronglyMeasurable.mul hc.aestronglyMeasurable
  apply (hF.norm.mul_const (∏i,L i^(σ i))).mono' ?_ ?_
  · simpa only [kernel,Pi.mul_apply,mul_assoc] using hmeas
  · filter_upwards [] with p
    exact (norm_kernel q L hL F σ p.1 p.2).le

omit hL hF in
lemma continuous_power (v : Index) : Continuous (fun p : Space×ℝ => powerWeight (shift σ p.1 p.2) v) := by
  simp only [powerWeight,shift_slice,DualLProduct.verticalSlice]
  fun_prop

omit hL hF in
lemma norm_power_shift (v : Index) (p : Space×ℝ) :
    ‖powerWeight (shift σ p.1 p.2) v‖=realWeight (fun i => (σ i:ℂ)) v := by
  simp only [norm_powerWeight,realWeight,shift_re,ofReal_re]

lemma integrable_power (v : Index) :
    Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*powerWeight (shift σ p.1 p.2) v) (measure U) := by
  exact (integrable_kernel (q:=q) L hL F σ U hF).mul_bdd (continuous_power σ v).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_power_shift σ v p).le))

/-- Fubini applies to the actual inverse sample, including its original 1/V and (2pi)^-4 factors. -/
lemma sample_product (V : ℝ) (v : Index) :
    sample q L F σ V U v=(V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ *
      ∫p : Space×ℝ,kernel q L F σ p.1 p.2*powerWeight (shift σ p.1 p.2) v ∂measure U := by
  rw [sample,measure,integral_prod _ (integrable_power (q:=q) L hL F σ U hF v)]

variable (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)

lemma integrable_term (v : Index) :
    Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*SignedHSeries.term χ w (shift σ p.1 p.2) v) (measure U) := by
  have h := (integrable_power (q:=q) L hL F σ U hF v).const_mul (HSeriesMellin.coefficient χ w v)
  simpa only [HSeriesMellin.term_eq,mul_left_comm,mul_assoc] using h

lemma coefficient_sample (V : ℝ) (v : Index) :
    HSeriesMellin.coefficient χ w v*sample q L F σ V U v=
      (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ *
        ∫p : Space×ℝ,kernel q L F σ p.1 p.2*SignedHSeries.term χ w (shift σ p.1 p.2) v ∂measure U := by
  rw [sample_product L hL F σ U hF V v]
  simp only [HSeriesMellin.term_eq,mul_left_comm (kernel q L F σ _ _) (HSeriesMellin.coefficient χ w v),integral_const_mul]
  ring

omit hL hF in
/-- The absolute term norms have no hidden dependence on y; all initial Mellin coordinates remain to the right of one. -/
lemma summable_integral_norm (hσ : ∀i,1<σ i) :
    Summable (fun v : Index => ∫p : Space×ℝ,
      ‖kernel q L F σ p.1 p.2*SignedHSeries.term χ w (shift σ p.1 p.2) v‖ ∂measure U) := by
  have h := (SignedHSeries.summable_norm_term χ w (fun i => (σ i:ℂ)) hσ).mul_left
    (∫p : Space×ℝ,‖kernel q L F σ p.1 p.2‖ ∂measure U)
  simpa only [norm_mul,norm_term_shift,integral_mul_const] using h

lemma summable_samples (hσ : ∀i,1<σ i) (V : ℝ) :
    Summable (fun v : Index => ‖HSeriesMellin.coefficient χ w v*sample q L F σ V U v‖) := by
  have h : Summable (fun v : Index => ‖∫p : Space×ℝ, kernel q L F σ p.1 p.2*
      SignedHSeries.term χ w (shift σ p.1 p.2) v ∂measure U‖) :=
    (summable_integral_norm L F σ U χ w hσ).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  simpa only [coefficient_sample L hL F σ U hF χ w V,norm_mul] using
    h.mul_left ‖(V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹‖

/-- The genuine H coefficient sum and both Mellin integrations commute on the initial line. -/
theorem sum_eq_Z (hσ : ∀i,1<σ i) (V : ℝ) :
    (∑'v : Index,HSeriesMellin.coefficient χ w v*sample q L F σ V U v)=
      (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ *
        ∫p : Space×ℝ,kernel q L F σ p.1 p.2*SignedHSeries.Z χ w (shift σ p.1 p.2) ∂measure U := by
  simp only [coefficient_sample L hL F σ U hF χ w V,tsum_mul_left]
  rw [integral_tsum_of_summable_integral_norm (integrable_term L hL F σ U hF χ w)
    (summable_integral_norm L F σ U χ w hσ)]
  simp only [SignedHSeries.Z,tsum_mul_left]

/-- The principal character term is present in the actual five-variable H/Mellin identity. -/
theorem sum_eq_principal_nonprincipal (hσ : ∀i,1<σ i) (V : ℝ) :
    (∑'v : Index,HSeriesMellin.coefficient χ w v*sample q L F σ V U v)=
      (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ *
        ∫p : Space×ℝ,kernel q L F σ p.1 p.2*(DualAllPrimes.principal χ (shift σ p.1 p.2)+
          SignedHDual.nonprincipal χ w (shift σ p.1 p.2)) ∂measure U := by
  rw [sum_eq_Z L hL F σ U hF χ w hσ V]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  rw [SignedHDual.Z_eq χ w _ (by intro i;simpa only [shift_re] using hσ i)]

end DirichletWeylBound.AnisotropicHExchange
