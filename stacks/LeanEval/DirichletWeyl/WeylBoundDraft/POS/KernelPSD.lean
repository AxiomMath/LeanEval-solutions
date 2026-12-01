module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

/-!
# Abstract Fubini positivity for kernel operators `θ ∘ θ*` (BLUEPRINT-POS.md, node POS-PSD)

Let `Θ : X → Y → ℂ` be a kernel, `w : Y → ℝ` a weight.  The antilinear transform
`θ* F (y) = ∫ conj (F x) Θ x y ∂μ` (matching `POS.shintani`) and the operator
`M F (x) = ∫ w y * Θ x y * conj (θ* F y) ∂ν` (matching `POS.Maff`; `M` is linear in `F`, since `θ*` is
antilinear and then conjugated) satisfy
`∫ conj (F x) * M F x ∂μ = ∫ w y * ‖θ* F y‖² ∂ν`.
No measurability/σ-finiteness assumptions are needed beyond integrability of the combined integrand.
-/

@[expose] public section

open MeasureTheory

namespace DirichletWeylBound.POS

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Antilinear transform `θ* F (y) = ∫ conj (F x) * Θ x y ∂μ`. -/
noncomputable def kernelTransform (μ : Measure X) (Θ : X → Y → ℂ) (F : X → ℂ) (y : Y) : ℂ :=
  ∫ x, star (F x) * Θ x y ∂μ

/-- Kernel operator `M F (x) = ∫ w y * Θ x y * conj (θ* F y) ∂ν`. -/
noncomputable def kernelOp (μ : Measure X) (ν : Measure Y) (Θ : X → Y → ℂ) (w : Y → ℝ)
    (F : X → ℂ) (x : X) : ℂ :=
  ∫ y, (w y : ℂ) * Θ x y * star (kernelTransform μ Θ F y) ∂ν

/-- **Fubini positivity**: `∫ conj F * M F = ∫ w ‖θ* F‖²`, under joint integrability of
`(x,y) ↦ conj (F x) * (w y * Θ x y * conj (θ* F y))`. -/
theorem integral_conj_mul_kernelOp (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (Θ : X → Y → ℂ) (w : Y → ℝ)
    (F : X → ℂ)
    (hint : Integrable (fun p : X × Y =>
      star (F p.1) * ((w p.2 : ℂ) * Θ p.1 p.2 * star (kernelTransform μ Θ F p.2)))
      (μ.prod ν)) :
    ∫ x, star (F x) * kernelOp μ ν Θ w F x ∂μ =
      ((∫ y, w y * ‖kernelTransform μ Θ F y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  have h1 : ∫ x, star (F x) * kernelOp μ ν Θ w F x ∂μ =
      ∫ x, ∫ y, star (F x) * ((w y : ℂ) * Θ x y * star (kernelTransform μ Θ F y)) ∂ν ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [kernelOp]
    rw [integral_const_mul]
  rw [h1, integral_integral_swap hint,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have : ∀ x, star (F x) * ((w y : ℂ) * Θ x y * star (kernelTransform μ Θ F y)) =
      (star (F x) * Θ x y) * ((w y : ℂ) * star (kernelTransform μ Θ F y)) := fun x => by ring
  simp only [this]
  rw [integral_mul_const]
  show kernelTransform μ Θ F y * _ = _
  have h2 := Complex.mul_conj (kernelTransform μ Θ F y)
  rw [Complex.normSq_eq_norm_sq] at h2
  have h3 : ((‖kernelTransform μ Θ F y‖ : ℝ) : ℂ) ^ 2 =
      kernelTransform μ Θ F y * star (kernelTransform μ Θ F y) := by
    rw [← Complex.ofReal_pow, ← h2]; rfl
  push_cast
  rw [h3]
  ring

/-- Corollary: the quadratic form is real and nonnegative when `w ≥ 0`. -/
theorem integral_conj_mul_kernelOp_nonneg (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (Θ : X → Y → ℂ)
    (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (F : X → ℂ)
    (hint : Integrable (fun p : X × Y =>
      star (F p.1) * ((w p.2 : ℂ) * Θ p.1 p.2 * star (kernelTransform μ Θ F p.2)))
      (μ.prod ν)) :
    0 ≤ (∫ x, star (F x) * kernelOp μ ν Θ w F x ∂μ).re ∧
      (∫ x, star (F x) * kernelOp μ ν Θ w F x ∂μ).im = 0 := by
  rw [integral_conj_mul_kernelOp μ ν Θ w F hint]
  refine ⟨?_, by simp⟩
  simpa using integral_nonneg fun y => mul_nonneg (hw y) (sq_nonneg _)

end DirichletWeylBound.POS
