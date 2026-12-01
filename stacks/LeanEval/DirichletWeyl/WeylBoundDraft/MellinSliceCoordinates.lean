module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLProduct
public import Mathlib.MeasureTheory.Group.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinSliceCoordinates
open Complex MeasureTheory ProductMellin

/-- The spectral direction (-1,-1,-1,+1), with its three transverse coordinates. -/
def point (r : ℝ) (u : Fin 3 → ℝ) : Space 4 :=
  WithLp.toLp 2 ![u 0-r,u 1-r,u 2-r,r]

def offset (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![u 0,u 1,u 2,0]

/-- The shear has a literal measurable inverse. -/
def shear : (ℝ × (Fin 3 → ℝ)) ≃ᵐ (ℝ × (Fin 3 → ℝ)) where
  toFun p := (p.1,fun i => p.2 i-p.1)
  invFun p := (p.1,fun i => p.2 i+p.1)
  left_inv := by intro p; ext i <;> simp
  right_inv := by intro p; ext i <;> simp
  measurable_toFun := by
    change Measurable (fun p : ℝ × (Fin 3 → ℝ) => (p.1,fun i => p.2 i-p.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × (Fin 3 → ℝ) => (p.1,fun i => p.2 i+p.1))
    fun_prop

/-- Exact Jacobian one follows from translation invariance in every fiber. -/
theorem measurePreserving_shear : MeasurePreserving shear := by
  have h := (MeasureTheory.MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (μc := (volume : Measure (Fin 3 → ℝ))) (μd := volume)
    (g := fun r (u : Fin 3 → ℝ) => fun i => u i-r) (by fun_prop) ?_
  · exact h
  · filter_upwards [] with r
    exact (measurePreserving_sub_right (volume : Measure (Fin 3 → ℝ)) (fun _ => r)).map_eq

/-- The actual Euclidean coordinate map and its product-measure normalization. -/
def equivalence : (ℝ × (Fin 3 → ℝ)) ≃ᵐ Space 4 :=
  shear.trans (CoordinateIntegral.coordinateEquiv (3 : Fin 4))

theorem equivalence_apply (p : ℝ × (Fin 3 → ℝ)) : equivalence p = point p.1 p.2 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem measurePreserving_equivalence : MeasurePreserving equivalence :=
  (CoordinateIntegral.measurePreserving_coordinateEquiv (3 : Fin 4)).comp measurePreserving_shear

/-- Signed vertical slices coincide exactly with the actual Mellin coordinates. -/
theorem verticalLine_point (σ : Fin 4 → ℝ) (r : ℝ) (u : Fin 3 → ℝ) :
    verticalLine σ (point r u) = DualLProduct.verticalSlice σ (offset u) r := by
  funext i
  fin_cases i <;> simp [verticalLine,point,DualLProduct.verticalSlice,offset,mul_comm]

/-- Actual full-product integrability transfers through the spectral shear. -/
theorem integrable_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space 4 → E} (hF : Integrable F) :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => F (point p.1 p.2)) := by
  have h := measurePreserving_equivalence.integrable_comp_of_integrable hF
  simpa only [Function.comp_def,equivalence_apply] using h

/-- Full Fubini decomposition along the signed spectral direction, with exact measure. -/
theorem integral_eq_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Space 4 → E} (hF : Integrable F) :
    (∫ t : Space 4, F t) = ∫ u : Fin 3 → ℝ, ∫ r : ℝ, F (point r u) := by
  rw [← measurePreserving_equivalence.integral_comp' F]
  simp_rw [equivalence_apply]
  exact integral_prod_symm _ (integrable_point hF)

/-- Each original spectral coordinate is controlled by the Euclidean norm. -/
theorem abs_parameter_le (r : ℝ) (u : Fin 3 → ℝ) : |r| ≤ ‖point r u‖ := by
  simpa [point,Real.norm_eq_abs]
    using PiLp.norm_apply_le (point r u) (3 : Fin 4)

/-- Transverse variables are sums of two original coordinates. -/
theorem norm_offset_le (r : ℝ) (u : Fin 3 → ℝ) : ‖u‖ ≤ 2*‖point r u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hu : |u i-r| ≤ ‖point r u‖ := by
    fin_cases i
    · simpa [point,Real.norm_eq_abs] using PiLp.norm_apply_le (point r u) (0 : Fin 4)
    · simpa [point,Real.norm_eq_abs] using PiLp.norm_apply_le (point r u) (1 : Fin 4)
    · simpa [point,Real.norm_eq_abs] using PiLp.norm_apply_le (point r u) (2 : Fin 4)
  have hab := abs_add_le (u i-r) r
  have he : u i-r+r=u i := by ring
  rw [he] at hab
  rw [Real.norm_eq_abs]
  linarith [abs_parameter_le r u]

end DirichletWeylBound.MellinSliceCoordinates
