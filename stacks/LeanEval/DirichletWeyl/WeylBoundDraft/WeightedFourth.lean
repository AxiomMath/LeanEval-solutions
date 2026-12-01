module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.WeightedFourth

open MeasureTheory

/-- The tangent-line inequality for the fourth power. -/
theorem fourth_tangent (x c : ℝ) : 4 * c ^ 3 * x - 3 * c ^ 4 ≤ x ^ 4 := by
  have h : 0 ≤ (x - c) ^ 2 * ((x + c) ^ 2 + 2 * c ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

/-- Weighted fourth-power Jensen inequality with any positive upper bound for the mass. -/
theorem integral_fourth_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hiw : Integrable w μ) (hiwf : Integrable (fun x => w x * f x) μ)
    (hiwf4 : Integrable (fun x => w x * f x ^ 4) μ)
    (A : ℝ) (hA : 0 < A) (hmass : ∫ x, w x ∂μ ≤ A) :
    (∫ x, w x * f x ∂μ) ^ 4 ≤ A ^ 3 * ∫ x, w x * f x ^ 4 ∂μ := by
  let X := ∫ x, w x * f x ∂μ
  let c := X / A
  have ht : ∀ x, 4 * c ^ 3 * (w x * f x) - 3 * c ^ 4 * w x ≤ w x * f x ^ 4 := by
    intro x
    nlinarith [mul_le_mul_of_nonneg_left (fourth_tangent (f x) c) (hw x)]
  have hi := integral_mono ((hiwf.const_mul _).sub (hiw.const_mul _)) hiwf4 ht
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hiwf.const_mul _) (hiw.const_mul _), integral_const_mul,
    integral_const_mul] at hi
  have hc4 : 0 ≤ 3 * c ^ 4 := by positivity
  have hi' : 4 * c ^ 3 * X - 3 * c ^ 4 * A ≤ ∫ x, w x * f x ^ 4 ∂μ := by
    dsimp [X]
    nlinarith [mul_le_mul_of_nonneg_left hmass hc4]
  have hid : 4 * c ^ 3 * X - 3 * c ^ 4 * A = X ^ 4 / A ^ 3 := by
    dsimp [c]
    field_simp
    ring
  rw [hid] at hi'
  exact (div_le_iff₀ (by positivity : 0 < A ^ 3)).mp hi' |>.trans_eq (by ring)

/-- An integral dominated by a weighted norm inherits the weighted fourth-moment bound. -/
theorem norm_integral_fourth_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α → ℝ) (F : α → ℂ) (hw : ∀ x, 0 ≤ w x)
    (hiw : Integrable w μ) (hiwn : Integrable (fun x => w x * ‖F x‖) μ)
    (hiwn4 : Integrable (fun x => w x * ‖F x‖ ^ 4) μ)
    (G : α → ℂ) (hbound : ∀ x, ‖G x‖ ≤ w x * ‖F x‖)
    (A : ℝ) (hA : 0 < A) (hmass : ∫ x, w x ∂μ ≤ A) :
    ‖∫ x, G x ∂μ‖ ^ 4 ≤ A ^ 3 * ∫ x, w x * ‖F x‖ ^ 4 ∂μ := by
  have hnorm : ‖∫ x, G x ∂μ‖ ≤ ∫ x, w x * ‖F x‖ ∂μ :=
    norm_integral_le_of_norm_le hiwn (Filter.Eventually.of_forall hbound)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 4).trans
    (integral_fourth_le w (fun x => ‖F x‖) hw hiw hiwn hiwn4 A hA hmass)

/-- Fubini transfers weighted integral domination into an averaged fourth moment. -/
theorem averaged_norm_integral_fourth_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν]
    (w : β → ℝ) (F G : α → β → ℂ) (hw : ∀ y, 0 ≤ w y)
    (hiw : Integrable w ν)
    (hiwn : ∀ᵐ x ∂μ, Integrable (fun y => w y * ‖F x y‖) ν)
    (hiwn4 : Integrable (fun p : α × β => w p.2 * ‖F p.1 p.2‖ ^ 4) (μ.prod ν))
    (hbound : ∀ x y, ‖G x y‖ ≤ w y * ‖F x y‖)
    (A : ℝ) (hA : 0 < A) (hmass : ∫ y, w y ∂ν ≤ A) :
    (∫ x, ‖∫ y, G x y ∂ν‖ ^ 4 ∂μ) ≤
      A ^ 3 * ∫ y, w y * (∫ x, ‖F x y‖ ^ 4 ∂μ) ∂ν := by
  have hpoint : ∀ᵐ x ∂μ, ‖∫ y, G x y ∂ν‖ ^ 4 ≤
      A ^ 3 * ∫ y, w y * ‖F x y‖ ^ 4 ∂ν := by
    filter_upwards [hiwn, hiwn4.prod_right_ae] with x hx hx4
    exact norm_integral_fourth_le w (F x) hw hiw hx hx4 (G x) (hbound x) A hA hmass
  calc
    _ ≤ ∫ x, A ^ 3 * (∫ y, w y * ‖F x y‖ ^ 4 ∂ν) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
        (hiwn4.integral_prod_left.const_mul _) hpoint
    _ = A ^ 3 * ∫ y, ∫ x, w y * ‖F x y‖ ^ 4 ∂μ ∂ν := by
      rw [integral_const_mul, integral_integral_swap hiwn4]
    _ = _ := by simp_rw [integral_const_mul]

end DirichletWeylBound.WeightedFourth
