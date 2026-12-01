module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinEdges
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripVerticalResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinShift
open Complex Real MeasureTheory Set Filter QuadraticMellinKernel VerticalContour
open scoped Topology ContDiff ComplexConjugate

/-- The pole has been translated to zero, retaining its actual regularized value. -/
def centered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (φ ψ : ℝ → ℂ) (z : ℂ) : ℂ :=
  completedKernel χ φ ψ (z + 1)

lemma centered_div_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ ψ : ℝ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    centered χ φ ψ z / z = kernel q φ ψ (z + 1) := by
  rw [centered, completed_eq_mul χ φ ψ (by simpa using hz), add_sub_cancel_right,
    mul_div_cancel_left₀ _ hz]

lemma centered_div_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ ψ : ℝ → ℂ) (a t : ℝ) (ha : a ≠ 0) :
    centered χ φ ψ ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I) =
      kernel q φ ψ (((a + 1 : ℝ) : ℂ) + I * t) := by
  have hz : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h
    exact ha (by simpa using congrArg Complex.re h)
  rw [centered_div_eq χ φ ψ hz]
  congr 1
  push_cast
  ring

lemma horizontal_centered_div_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ ψ : ℝ → ℂ) (a b t : ℝ) (ht : t ≠ 0) :
    horizontalIntegral (fun z => centered χ φ ψ z / z) a b t =
      horizontalIntegral (kernel q φ ψ) (a + 1) (b + 1) t := by
  unfold horizontalIntegral
  calc
    _ = ∫ x in a..b, kernel q φ ψ (((x + 1 : ℝ) : ℂ) + (t : ℂ) * I) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [centered_div_eq χ φ ψ (by
        intro h
        exact ht (by simpa using congrArg Complex.im h))]
      congr 1
      push_cast
      ring
    _ = _ := intervalIntegral.integral_comp_add_right (fun x : ℝ => kernel q φ ψ ((x : ℂ) + (t : ℂ) * I)) 1

lemma pole_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    verticalIntegral (kernel q φ ψ) (5 / 4) - verticalIntegral (kernel q φ ψ) (3 / 4) =
      (2 * Real.pi : ℂ) * (QuadraticConstantPairing.moment φ *
        conj (QuadraticConstantPairing.moment ψ) / (QuadraticConstantVector.covolume q : ℂ)) := by
  have hF : DifferentiableOn ℂ (centered χ φ ψ) {z | z.re ∈ uIcc (-(1 / 4 : ℝ)) (1 / 4)} := by
    intro z hz
    have hr : 1 / 2 ≤ (z + 1).re := by
      simp only [mem_ofPred_eq, uIcc_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4), mem_Icc] at hz
      simp only [add_re, one_re]
      linarith [hz.1]
    exact ((differentiable_completedKernel χ hχ φ ψ hφ.continuous hψ ha hc hφs hψs hr).comp z
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hplus : Integrable (fun t : ℝ => centered χ φ ψ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) /
      (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simp_rw [centered_div_vertical χ φ ψ _ _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    exact QuadraticMellinEdges.integrable_vertical χ hχ φ ψ hφ hψ ha hc hφs hψs
      (σ := (1 / 4 : ℝ) + 1) (by norm_num) (by norm_num) (by norm_num)
  have hminus : Integrable (fun t : ℝ => centered χ φ ψ (((-(1 / 4) : ℝ) : ℂ) + (t : ℂ) * I) /
      (((-(1 / 4) : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simp_rw [centered_div_vertical χ φ ψ _ _ (by norm_num : (-(1 / 4) : ℝ) ≠ 0)]
    exact QuadraticMellinEdges.integrable_vertical χ hχ φ ψ hφ hψ ha hc hφs hψs
      (σ := -(1 / 4 : ℝ) + 1) (by norm_num) (by norm_num) (by norm_num)
  have hlim {l : Filter ℝ} (ht : Tendsto (fun t : ℝ => |t|) l atTop) :
      Tendsto (horizontalIntegral (fun z => centered χ φ ψ z / z) (-(1 / 4)) (1 / 4)) l (𝓝 0) := by
    have h := QuadraticMellinEdges.horizontal_tendsto_zero χ hχ φ ψ hφ hψ ha hc hφs hψs
      (u := 3 / 4) (v := 5 / 4) (by norm_num) (by norm_num) (by norm_num) ht
    apply h.congr'
    filter_upwards [ht.eventually_ne_atTop 0] with t ht0
    rw [horizontal_centered_div_eq χ φ ψ _ _ _ (fun h => ht0 (by simp [h]))]
    norm_num
  have h := StripVerticalResidue.vertical_residue_formula (centered χ φ ψ) (1 / 4)
    (by norm_num) hF hplus (by simpa only [Complex.ofReal_neg] using hminus) (hlim tendsto_abs_atTop_atTop) (hlim tendsto_abs_atBot_atTop)
  unfold verticalIntegral at h ⊢
  simp_rw [centered_div_vertical χ φ ψ _ _ (by norm_num : (1 / 4 : ℝ) ≠ 0),
    centered_div_vertical χ φ ψ _ _ (by norm_num : (-(1 / 4) : ℝ) ≠ 0)] at h
  simpa only [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num,
    show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, centered, zero_add,
    value_one χ hχ φ ψ hψ hc hψs, mul_comm I] using h

end DirichletWeylBound.QuadraticMellinShift
