module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledVariationTransfer
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScaledCutoffVariation
open MeasureTheory

/-- Real rescaling preserves the total variation of a differentiable vector-valued cutoff. -/
theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ→E} (hκ : ContDiff ℝ 1 κ) {R : ℝ} (hR : 0<R)
    (hi : Integrable (deriv κ)) :
    ContDiff ℝ 1 (fun v=>κ (v/R)) ∧ Integrable (deriv (fun v=>κ (v/R))) ∧
      (∫v : ℝ,‖deriv (fun v=>κ (v/R)) v‖) = ∫v : ℝ,‖deriv κ v‖ := by
  have hd (v : ℝ) : deriv (fun v=>κ (v/R)) v = R⁻¹ • deriv κ (v/R) := by
    simpa only [one_div,Function.comp_def,id_eq] using
      (((hκ.differentiable (by norm_num)).differentiableAt.hasDerivAt).scomp v
        ((hasDerivAt_id v).div_const R)).deriv
  have he : deriv (fun v=>κ (v/R)) = fun v=>R⁻¹ • deriv κ (v/R) := funext hd
  refine ⟨hκ.comp (contDiff_id.div_const R),?_,?_⟩
  · rw [he]
    exact (hi.comp_div hR.ne').smul _
  · simp_rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    rw [integral_const_mul,Measure.integral_comp_div (fun v : ℝ=>‖deriv κ v‖) R,
      abs_of_pos hR,smul_eq_mul]
    exact inv_mul_cancel_left₀ hR.ne' _

/-- Scaled-cutoff variation with amplitude assumptions restricted to its actual support. -/
theorem cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : ℝ→E} {κ : ℝ→ℂ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) {M Δ B V R : ℝ}
    (hΔ : 0<Δ) (hR : 0<R) (hM : 0≤M) (hB : 0≤B)
    (hb : ∀v∈tsupport (fun v=>κ (v/R)),‖f v‖≤M) (hκb : ∀v,‖κ v‖≤B)
    (hdf : ∀v∈tsupport (fun v=>κ (v/R)),‖deriv f v‖≤M*Δ*(1/(1+Δ*|v|)^2))
    (hiκ : Integrable (deriv κ)) (hV : (∫v : ℝ,‖deriv κ v‖)≤V) :
    (∀v,‖κ (v/R) • f v‖≤B*M) ∧ Integrable (deriv (fun v=>κ (v/R) • f v)) ∧
      (∫v : ℝ,‖deriv (fun v=>κ (v/R) • f v) v‖)≤
        M*(B*ScaledVariationTransfer.kernelMass+V) := by
  obtain ⟨hs,hi,hvar⟩ := rescale hκ hR hiκ
  exact ScaledVariationTransfer.cutoff_variation_on_support hf hs hΔ hM hB hb
    (fun v=>hκb (v/R)) hdf hi (hvar.trans_le hV)

end DirichletWeylBound.ScaledCutoffVariation
