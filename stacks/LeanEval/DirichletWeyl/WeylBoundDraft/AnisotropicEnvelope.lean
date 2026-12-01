module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicEnvelope
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- A transverse envelope gives actual five-variable amplitude integrability; its length
factor is precisely 2U before division by V. -/
theorem integrable_norm_le (F : Amplitude) (σ : Fin 4 → ℝ) (g : Space → ℝ)
    (hg : ∀t,0≤g t) (B U : ℝ) (hU : 0≤U)
    (hF : Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2))
    (hgi : Integrable (fun t : Space => (1+‖t‖)^2*g t))
    (hgB : (∫t : Space,(1+‖t‖)^2*g t)≤B)
    (hfg : ∀t y,y∈Icc (-U) U → ‖F (verticalLine σ t) y‖≤g t) :
    Integrable (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) (AnisotropicHExchange.measure U) ∧
    (∫p : Space×ℝ,‖F (verticalLine σ p.1) p.2‖ ∂AnisotropicHExchange.measure U)≤2*U*B := by
  let W : Space → ℝ := fun t => (1+‖t‖)^2*g t
  have hw (t : Space) : g t≤W t := by
    dsimp [W]
    have h : 1≤(1+‖t‖)^2 := by nlinarith [norm_nonneg t]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hg t)
  have hc : Integrable (fun _y : ℝ => (1:ℝ)) (volume.restrict (Icc (-U) U)) := integrable_const 1
  have hprod : Integrable (fun p : Space×ℝ => W p.1) (AnisotropicHExchange.measure U) := by
    simpa only [mul_one,W,AnisotropicHExchange.measure] using hgi.mul_prod hc
  have hp : ∀ᵐ p : Space×ℝ ∂AnisotropicHExchange.measure U,‖F (verticalLine σ p.1) p.2‖≤W p.1 := by
    have hy : ∀ᵐ p : Space×ℝ ∂AnisotropicHExchange.measure U,p.2∈Icc (-U) U :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)).mpr
        (Filter.Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Icc))
    filter_upwards [hy] with p hp
    exact (hfg p.1 p.2 hp).trans (hw p.1)
  have hi := hprod.mono' hF.aestronglyMeasurable hp
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫p : Space×ℝ,W p.1 ∂AnisotropicHExchange.measure U := integral_mono_ae hi.norm hprod hp
    _ = 2*U*(∫t : Space,W t) := by
      rw [AnisotropicHExchange.measure,integral_prod _ hprod]
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      rw [←Measure.real,Real.volume_real_Icc_of_le (by linarith : -U≤U),integral_const_mul]
      ring
    _ ≤ 2*U*B := mul_le_mul_of_nonneg_left hgB (by positivity)

end DirichletWeylBound.AnisotropicEnvelope
