module
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.H1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.LocalCutoffCalculus
open Complex
open scoped Topology ContDiff

/-- A fixed real cutoff applied to a genuine real component of a complex function. -/
@[expose] def cut (η : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) : ℂ → ℝ :=
  fun z => η z * ℓ (F z)

theorem support_cut (η : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) :
    tsupport (cut η ℓ F) ⊆ tsupport η := tsupport_mul_subset_left

theorem compactSupport_cut {η : ℂ → ℝ} (hη : HasCompactSupport η)
    (ℓ : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) : HasCompactSupport (cut η ℓ F) :=
  hη.mul_right

/-- The actual product is smooth also across the complement of the upper half-plane. -/
theorem contDiff_cut {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ {z : ℂ | 0 < z.im}) (ℓ : ℂ →L[ℝ] ℝ) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) : ContDiff ℝ ∞ (cut η ℓ F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ {z : ℂ | 0 < z.im}
  · exact hη.contDiffAt.mul (ℓ.contDiff.contDiffAt.comp z
      (hF.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)))
  · have hzt : z ∉ tsupport η := fun h => hz (hs h)
    have he : cut η ℓ F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hzt] with w hw
      have hw0 : η w = 0 := by
        by_contra h
        exact hw (subset_closure h)
      simp only [cut, hw0, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The literal Euclidean directional product rule, with both factors retained. -/
theorem fderiv_cut {η : ℂ → ℝ} {F : ℂ → ℂ} (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ}
    (hη : DifferentiableAt ℝ η z) (hF : DifferentiableAt ℝ F z) (v : ℂ) :
    fderiv ℝ (cut η ℓ F) z v =
      fderiv ℝ η z v * ℓ (F z) + η z * ℓ (fderiv ℝ F z v) := by
  have h := hη.hasFDerivAt.mul (ℓ.hasFDerivAt.comp z hF.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.fderiv
  change fderiv ℝ (η * ⇑ℓ ∘ F) z v = _
  simpa only [Pi.mul_apply, Function.comp_apply, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, mul_comm, add_comm] using he

/-- Real-linear derivative norms on the complex plane are bounded by its genuine coordinate values. -/
theorem opNorm_le_coordinates (L : ℂ →L[ℝ] ℝ) : ‖L‖ ≤ |L 1| + |L I| := by
  apply L.opNorm_le_bound (by positivity)
  intro z
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  calc
    ‖L z‖ = ‖z.re * L 1 + z.im * L I‖ := by
      conv_lhs => rw [hz]
      simp only [map_add, map_smul, smul_eq_mul]
    _ ≤ |z.re| * |L 1| + |z.im| * |L I| := by
      simpa only [Real.norm_eq_abs, abs_mul] using norm_add_le (z.re * L 1) (z.im * L I)
    _ ≤ ‖z‖ * |L 1| + ‖z‖ * |L I| :=
      add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (abs_im_le_norm z) (abs_nonneg _))
    _ = (|L 1| + |L I|) * ‖z‖ := by ring

/-- The genuine Riesz gradient has controlled squared norm in these same coordinates. -/
theorem gradient_sq_le_coordinates (f : ℂ → ℝ) (z : ℂ) :
    ‖RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.grad f z‖ ^ 2 ≤
      2 * ((fderiv ℝ f z 1)^2 + (fderiv ℝ f z I)^2) := by
  have hn : ‖RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.grad f z‖ =
      ‖fderiv ℝ f z‖ := by
    exact (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
  rw [hn]
  have h := opNorm_le_coordinates (fderiv ℝ f z)
  nlinarith [norm_nonneg (fderiv ℝ f z), sq_nonneg (|fderiv ℝ f z 1| - |fderiv ℝ f z I|),
    sq_abs (fderiv ℝ f z 1), sq_abs (fderiv ℝ f z I)]

end DirichletWeylBound.LocalCutoffCalculus
