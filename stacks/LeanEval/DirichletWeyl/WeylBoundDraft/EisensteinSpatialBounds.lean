module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinSpatialKernel
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinSpatialBounds

open Complex EisensteinSpatialKernel

/-- The logarithmic gradient has exact hyperbolic length one. -/
theorem score_first_bounds (c d : ℝ) (p : Plane) (hy : 0 < p.2)
    (hD : denom c d p ≠ 0) :
    |scoreX c d p| ≤ 1/p.2 ∧ |scoreY c d p| ≤ 1/p.2 := by
  have h := (score_identities c d p hy.ne' hD).2
  have hk : 0 ≤ 1/p.2 := by positivity
  have hh : (1/p.2)^2 = 1/p.2^2 := by ring
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hk).mp
    rw [sq_abs,hh]
    nlinarith [sq_nonneg (scoreY c d p)]
  · apply (sq_le_sq₀ (abs_nonneg _) hk).mp
    rw [sq_abs,hh]
    nlinarith [sq_nonneg (scoreX c d p)]

/-- The Hessian of log(y/D) expressed through its first derivatives. -/
theorem score_second_identities (c d : ℝ) (p : Plane) (hy : p.2 ≠ 0)
    (hD : denom c d p ≠ 0) :
    scoreXX c d p = (scoreX c d p)^2+scoreY c d p/p.2-1/p.2^2 ∧
    scoreXY c d p = scoreX c d p*scoreY c d p-scoreX c d p/p.2 ∧
    scoreYY c d p = (scoreY c d p)^2-scoreY c d p/p.2-1/p.2^2 := by
  unfold scoreXX scoreXY scoreYY scoreX scoreY
  constructor
  · field_simp; unfold denom; ring
  constructor <;> field_simp <;> unfold denom <;> ring

theorem score_second_bounds (c d : ℝ) (p : Plane) (hy : 0 < p.2)
    (hD : denom c d p ≠ 0) :
    |scoreXX c d p| ≤ 3/p.2^2 ∧ |scoreXY c d p| ≤ 3/p.2^2 ∧
      |scoreYY c d p| ≤ 3/p.2^2 := by
  obtain ⟨hA,hB⟩ := score_first_bounds c d p hy hD
  obtain ⟨hxx,hxy,hyy⟩ := score_second_identities c d p hy.ne' hD
  have hA2 : |(scoreX c d p)^2| ≤ (1/p.2)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hA 2)
  have hB2 : |(scoreY c d p)^2| ≤ (1/p.2)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hB 2)
  have hAy : |scoreX c d p/p.2| ≤ (1/p.2)/p.2 := by
    rw [abs_div,abs_of_pos hy]
    exact div_le_div_of_nonneg_right hA hy.le
  have hBy : |scoreY c d p/p.2| ≤ (1/p.2)/p.2 := by
    rw [abs_div,abs_of_pos hy]
    exact div_le_div_of_nonneg_right hB hy.le
  have hAB : |scoreX c d p*scoreY c d p| ≤ (1/p.2)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hA hB (abs_nonneg _) (by positivity)
  have hk : |1/p.2^2| = 1/p.2^2 := abs_of_nonneg (by positivity)
  constructor
  · rw [hxx]
    calc
      _ ≤ |(scoreX c d p)^2+scoreY c d p/p.2|+|1/p.2^2| := abs_sub _ _
      _ ≤ |(scoreX c d p)^2|+|scoreY c d p/p.2|+|1/p.2^2| := by gcongr; exact abs_add_le _ _
      _ ≤ (1/p.2)^2+(1/p.2)/p.2+1/p.2^2 := by rw [hk]; gcongr
      _ = _ := by ring
  constructor
  · rw [hxy]
    calc
      _ ≤ |scoreX c d p*scoreY c d p|+|scoreX c d p/p.2| := abs_sub _ _
      _ ≤ (1/p.2)^2+(1/p.2)/p.2 := add_le_add hAB hAy
      _ ≤ _ := by
        have h : 0 ≤ 1/p.2^2 := by positivity
        calc
          _ = 2*(1/p.2^2) := by ring
          _ ≤ 3*(1/p.2^2) := mul_le_mul_of_nonneg_right (by norm_num) h
          _ = _ := by ring
  · rw [hyy]
    calc
      _ ≤ |(scoreY c d p)^2-scoreY c d p/p.2|+|1/p.2^2| := abs_sub _ _
      _ ≤ |(scoreY c d p)^2|+|scoreY c d p/p.2|+|1/p.2^2| := by gcongr; exact abs_sub _ _
      _ ≤ (1/p.2)^2+(1/p.2)/p.2+1/p.2^2 := by rw [hk]; gcongr
      _ = _ := by ring

/-- A common continuous spatial control for the summand and its two-jets. -/
def control (s : ℂ) (y : ℝ) : ℝ :=
  1+‖s‖/y+(3*‖s‖+‖s‖^2)/y^2

theorem control_nonneg (s : ℂ) {y : ℝ} (hy : 0 < y) : 0 ≤ control s y := by
  unfold control; positivity

theorem continuousOn_control (s : ℂ) : ContinuousOn (control s) (Set.Ioi 0) := by
  unfold control
  fun_prop (disch := aesop)

theorem first_coefficient_bound (s : ℂ) {a y : ℝ} (hy : 0 < y) (ha : |a| ≤ 1/y) :
    ‖s*(a : ℂ)‖ ≤ control s y := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
  unfold control
  have h : 0 ≤ (3*‖s‖+‖s‖^2)/y^2 := by positivity
  nlinarith [show ‖s‖*(1/y)=‖s‖/y by ring]

theorem second_coefficient_bound (s : ℂ) {a b h y : ℝ} (hy : 0 < y)
    (ha : |a| ≤ 1/y) (hb : |b| ≤ 1/y) (hh : |h| ≤ 3/y^2) :
    ‖s*(h : ℂ)+s^2*(a : ℂ)*(b : ℂ)‖ ≤ control s y := by
  calc
    _ ≤ ‖s*(h : ℂ)‖+‖s^2*(a : ℂ)*(b : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖*|h| + ‖s‖^2 * |a| * |b| := by simp [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖s‖*(3/y^2)+‖s‖^2*(1/y)*(1/y) := by gcongr
    _ ≤ _ := by
      unfold control
      have h : 0 ≤ ‖s‖/y := by positivity
      nlinarith [show ‖s‖*(3/y^2)+‖s‖^2*(1/y)*(1/y)=(3*‖s‖+‖s‖^2)/y^2 by ring]

theorem one_le_control (s : ℂ) {y : ℝ} (hy : 0 < y) : 1 ≤ control s y := by
  unfold control
  have h1 : 0 ≤ ‖s‖/y := by positivity
  have h2 : 0 ≤ (3*‖s‖+‖s‖^2)/y^2 := by positivity
  linarith

/-- A common relative bound for all genuine first and second partial derivatives. -/
theorem derivative_bounds (c d : ℝ) (s : ℂ) (p : Plane) (hy : 0 < p.2)
    (hD : denom c d p ≠ 0) :
    ‖dx c d s p‖ ≤ control s p.2*‖base c d s p‖ ∧
    ‖dy c d s p‖ ≤ control s p.2*‖base c d s p‖ ∧
    ‖dxx c d s p‖ ≤ control s p.2*‖base c d s p‖ ∧
    ‖dxy c d s p‖ ≤ control s p.2*‖base c d s p‖ ∧
    ‖dyy c d s p‖ ≤ control s p.2*‖base c d s p‖ := by
  obtain ⟨hA,hB⟩ := score_first_bounds c d p hy hD
  obtain ⟨hAA,hAB,hBB⟩ := score_second_bounds c d p hy hD
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [dx,norm_mul]
    exact mul_le_mul_of_nonneg_right (first_coefficient_bound s hy hA) (norm_nonneg _)
  · rw [dy,norm_mul]
    exact mul_le_mul_of_nonneg_right (first_coefficient_bound s hy hB) (norm_nonneg _)
  · rw [dxx,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [pow_two,mul_assoc] using second_coefficient_bound s hy hA hA hAA
  · rw [dxy,norm_mul]
    exact mul_le_mul_of_nonneg_right (second_coefficient_bound s hy hA hB hAB) (norm_nonneg _)
  · rw [dyy,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [pow_two,mul_assoc] using second_coefficient_bound s hy hB hB hBB

/-- Coordinate coefficient bounds control the actual Frechet derivative norm. -/
theorem norm_gradient_le (a b : ℂ) : ‖gradient a b‖ ≤ ‖a‖+‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [gradient_apply]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real]
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  calc
    _ ≤ ‖v‖*‖a‖+‖v‖*‖b‖ := add_le_add
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = _ := by ring

end DirichletWeylBound.EisensteinSpatialBounds
