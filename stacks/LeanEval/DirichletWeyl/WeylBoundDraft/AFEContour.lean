module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernelGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFEContour

open Complex MeasureTheory Filter Set CompletedKernel VerticalContour
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def rightPiece (χ : DirichletCharacter ℂ q) (t c : ℝ) : ℂ :=
  verticalIntegral (fun z => kernel χ t z / z) c / (2 * Real.pi : ℂ)

theorem negative_line_reflection (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (t c : ℝ) :
    verticalIntegral (fun z => kernel χ t z / z) (-c) =
      -centralRootFactor χ t * verticalIntegral (fun z => kernel χ⁻¹ (-t) z / z) c := by
  unfold verticalIntegral
  have he (v : ℝ) :
      kernel χ t (((-c : ℝ) : ℂ) + (v : ℂ) * I) / (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
      -centralRootFactor χ t *
        (kernel χ⁻¹ (-t) ((c : ℂ) + ((-v : ℝ) : ℂ) * I) /
          ((c : ℂ) + ((-v : ℝ) : ℂ) * I)) := by
    have harg : (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
        -((c : ℂ) + ((-v : ℝ) : ℂ) * I) := by push_cast; ring
    rw [harg, kernel_reflection χ hχ, div_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  exact integral_neg_eq_self (fun v : ℝ => kernel χ⁻¹ (-t) ((c : ℂ) + (v : ℂ) * I) /
    ((c : ℂ) + (v : ℂ) * I)) volume

theorem LFunction_eq_two_pieces_of_contour (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχne : χ ≠ 1) (t c : ℝ) (hc : 0 < c)
    (hplus : Integrable (fun v : ℝ => kernel χ t ((c : ℂ) + (v : ℂ) * I) /
      ((c : ℂ) + (v : ℂ) * I)))
    (hminus : Integrable (fun v : ℝ => kernel χ t ((-c : ℂ) + (v : ℂ) * I) /
      ((-c : ℂ) + (v : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral (fun z => kernel χ t z / z) (-c) c) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral (fun z => kernel χ t z / z) (-c) c) atBot (𝓝 0)) :
    χ.LFunction (centralPoint t) = rightPiece χ t c + centralRootFactor χ t * rightPiece χ⁻¹ (-t) c := by
  have h := VerticalResidue.vertical_residue_formula (kernel χ t)
    (differentiable_kernel χ hχne t) c hc hplus hminus htop hbot
  rw [kernel_zero, negative_line_reflection χ hχ] at h
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi))
  unfold rightPiece
  field_simp
  linear_combination -h

/-- The exact two-piece contour identity for the genuine continued Dirichlet L-function. -/
theorem LFunction_eq_two_pieces (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    χ.LFunction (centralPoint t) = rightPiece χ t c + centralRootFactor χ t * rightPiece χ⁻¹ (-t) c := by
  apply LFunction_eq_two_pieces_of_contour χ hχ hχne t c hc
  · exact CompletedKernelGrowth.integrable_kernel_div_vertical χ hχ hχne t c hc.ne'
  · simpa only [Complex.ofReal_neg] using
      CompletedKernelGrowth.integrable_kernel_div_vertical χ hχ hχne t (-c) (neg_ne_zero.mpr hc.ne')
  · exact CompletedKernelGrowth.kernel_horizontal_tendsto_atTop χ hχ hχne t c hc
  · exact CompletedKernelGrowth.kernel_horizontal_tendsto_atBot χ hχ hχne t c hc

theorem norm_LFunction_le_two_pieces (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    ‖χ.LFunction (centralPoint t)‖ ≤ ‖rightPiece χ t c‖ + ‖rightPiece χ⁻¹ (-t) c‖ := by
  rw [LFunction_eq_two_pieces χ hχ hχne t c hc]
  simpa only [norm_mul, norm_centralRootFactor χ hχ, one_mul] using
    norm_add_le (rightPiece χ t c) (centralRootFactor χ t * rightPiece χ⁻¹ (-t) c)

end DirichletWeylBound.AFEContour
