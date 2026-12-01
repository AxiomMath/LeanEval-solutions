module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffCalculus

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.LocalCutoffMass
open MeasureTheory Complex
open LocalCutoffCalculus
open scoped ENNReal Topology ContDiff

/-- A squared mass integral is supported on the same actual topological support. -/
theorem mass_eq_restrict {F : Type*} [NormedAddCommGroup F] (f : ℂ → F)
    {S : Set ℂ} (hs : tsupport f ⊆ S) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖^2)) = ∫⁻ z in S, ENNReal.ofReal (‖f z‖^2) := by
  symm
  apply setLIntegral_eq_of_support_subset
  intro z hz
  apply hs
  apply subset_closure
  change f z ≠ 0
  intro he
  simp only [Function.mem_support, he, norm_zero, ne_eq, zero_pow (by decide : 2 ≠ 0),
    ENNReal.ofReal_zero, not_true_eq_false] at hz

/-- Global cutoff value mass reduces to the genuine flat mass on its fixed support chart. -/
theorem value_le {η : ℂ → ℝ} (ℓ : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ)
    {K : Set UpperHalfPlane} (hK : MeasurableSet K) (hs : tsupport η ⊆ UpperHalfPlane.coe '' K)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ z, |η z| ≤ M) :
    (∫⁻ z, ENNReal.ofReal (‖cut η ℓ F z‖^2)) ≤
      ENNReal.ofReal (M^2 * ‖ℓ‖^2) *
        ∫⁻ z : ℂ in UpperHalfPlane.coe '' K, ENNReal.ofReal (‖F z‖^2) := by
  rw [mass_eq_restrict _ ((support_cut η ℓ F).trans hs),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hK)
  intro z hz
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (LocalCutoffBounds.value_sq_le ℓ F hM (hv z))

/-- Global cutoff gradient mass retains both actual Euclidean derivative coordinates. -/
theorem gradient_le {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (ℓ : ℂ →L[ℝ] ℝ) {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    {K : Set UpperHalfPlane} (hK : MeasurableSet K) (hs : tsupport η ⊆ UpperHalfPlane.coe '' K)
    {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ z, |η z| ≤ M ∧ |fderiv ℝ η z 1| ≤ M ∧ |fderiv ℝ η z I| ≤ M) :
    (∫⁻ z, ENNReal.ofReal (‖RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.grad (cut η ℓ F) z‖^2)) ≤
      ENNReal.ofReal (8*(M^2 * ‖ℓ‖^2)) *
        ((∫⁻ z : ℂ in UpperHalfPlane.coe '' K, ENNReal.ofReal (‖F z‖^2)) +
          ∫⁻ z : ℂ in UpperHalfPlane.coe '' K, ENNReal.ofReal (‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2)) := by
  have hKs := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hK
  have hupper : UpperHalfPlane.coe '' K ⊆ {z : ℂ | 0 < z.im} := by rintro _ ⟨z,hz,rfl⟩; exact z.im_pos
  have hm : AEMeasurable (fun z : ℂ => ENNReal.ofReal (‖F z‖^2))
      (volume.restrict (UpperHalfPlane.coe '' K)) :=
    ((hF.continuousOn.mono hupper).aemeasurable hKs).norm.pow_const 2 |>.ennreal_ofReal
  rw [mass_eq_restrict _ ((RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.tsupport_grad_subset _).trans
    ((support_cut η ℓ F).trans hs)), ← lintegral_add_left' hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hKs
  intro z hz
  rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (LocalCutoffBounds.gradient_sq_le ℓ
    (hη.differentiable (by simp) z)
    ((hF.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hupper hz)))
    hM (hv z).1 (hv z).2.1 (hv z).2.2)

end DirichletWeylBound.LocalCutoffMass
