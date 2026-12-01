module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Shape of the main terms of a gradient cusp split

If `F : ℂ → ℂ` is `Ka + (Im x) Kb + O(e^{-c Im x})` and its derivative is
`A + (Im x) B + O(e^{-c' Im x}/Im x)` (high in the upper half-plane), then comparing increments along a
horizontal and a vertical unit segment (mean value inequality) shows `A 1 + y B 1 = O(e^{-cy})`,
`(Kb - A i - ½ B i) - y B i = O(e^{-cy})`; hence `A = Kb ⊗ d(Im)`, `B = 0`.
-/

@[expose] public section

namespace DirichletWeylBound.POS
open Complex

theorem gradShape_bounds (F : ℂ → ℂ) (Ka Kb : ℂ) (A B : ℂ →L[ℝ] ℂ) (M E c E' c' : ℝ) (hM : 0 < M)
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (hc : 0 < c) (hc' : 0 < c')
    (hd : ∀ x : ℂ, M ≤ x.im → DifferentiableAt ℝ F x)
    (hF : ∀ x : ℂ, M ≤ x.im → ‖F x - Ka - (x.im : ℂ) * Kb‖ ≤ E * Real.exp (-c * x.im))
    (hG : ∀ x : ℂ, M ≤ x.im → x.im * ‖fderiv ℝ F x - A - x.im • B‖ ≤ E' * Real.exp (-c' * x.im)) :
    (∀ y : ℝ, M ≤ y → ‖A 1 + (y : ℂ) * B 1‖ ≤
        (2 * E) * Real.exp (-c * y) + (E' / M) * Real.exp (-c' * y)) ∧
    (∀ y : ℝ, M ≤ y → ‖(Kb - A Complex.I - (1 / 2 : ℂ) * B Complex.I) + (y : ℂ) * (-B Complex.I)‖ ≤
        (2 * E) * Real.exp (-c * y) + (E' / M) * Real.exp (-c' * y)) := by
  have hG' : ∀ x : ℂ, M ≤ x.im → ‖fderiv ℝ F x - A - x.im • B‖ ≤ (E' / M) * Real.exp (-c' * x.im) := by
    intro x hx
    have h1 := hG x hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    nlinarith [norm_nonneg (fderiv ℝ F x - A - x.im • B)]
  -- exponential monotonicity
  have hmono : ∀ (k : ℝ), 0 < k → ∀ s t : ℝ, s ≤ t → Real.exp (-k * t) ≤ Real.exp (-k * s) := by
    intro k hk s t hst
    exact Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · intro y hy
    set w : ℂ := A 1 + (y : ℂ) * B 1 with hw
    let φ : ℝ → ℂ := fun t => F ((t : ℂ) + y * Complex.I) - (t : ℝ) • w
    have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) + y * Complex.I) 1 t := fun t =>
      ((hasDerivAt_id t).ofReal_comp).add_const _
    have hder : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ F ((t : ℂ) + y * Complex.I) 1 - w) t := by
      intro t
      have hx : M ≤ (((t : ℂ) + y * Complex.I)).im := by simpa using hy
      have := (hd _ hx).hasFDerivAt.comp_hasDerivAt t (hγ t)
      exact this.sub ((hasDerivAt_id t).smul_const w) |>.congr_deriv (by simp)
    have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ F ((t : ℂ) + y * Complex.I) 1 - w‖ ≤
        (E' / M) * Real.exp (-c' * y) := by
      intro t _
      have hx : M ≤ (((t : ℂ) + y * Complex.I)).im := by simpa using hy
      have := hG' _ hx
      have him : (((t : ℂ) + y * Complex.I)).im = y := by simp
      rw [him] at this
      refine le_trans ?_ this
      have := (ContinuousLinearMap.le_opNorm (fderiv ℝ F ((t : ℂ) + y * Complex.I) - A - y • B) 1)
      simp only [norm_one, mul_one] at this
      refine le_trans (le_of_eq ?_) this
      simp [hw, Complex.real_smul]
      ring_nf
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t _ => (hder t).continuousAt.continuousWithinAt
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
      (fun t ht => (hder t).hasDerivWithinAt) hb 1 (Set.right_mem_Icc.2 zero_le_one)
    simp only [sub_zero, mul_one] at key
    have e1 := hF (((1 : ℝ) : ℂ) + y * Complex.I) (by simpa using hy)
    have e0 := hF (((0 : ℝ) : ℂ) + y * Complex.I) (by simpa using hy)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at e1 e0
    have hw' : w = (F (((1 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb) -
        (F (((0 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb) - (φ 1 - φ 0) := by
      simp only [φ, Complex.real_smul]; push_cast; ring
    rw [hw']
    have n1 := norm_sub_le (F (((1 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb -
        (F (((0 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb)) (φ 1 - φ 0)
    have n2 := norm_sub_le (F (((1 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb)
        (F (((0 : ℝ) : ℂ) + y * Complex.I) - Ka - (y : ℂ) * Kb)
    linarith
  · intro y hy
    let ψ : ℝ → ℂ := fun t => F ((t : ℂ) * Complex.I) - t • A Complex.I - (t ^ 2 / 2) • B Complex.I
    have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := fun t => by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    have hder : ∀ t : ℝ, M ≤ t → HasDerivAt ψ
        (fderiv ℝ F ((t : ℂ) * Complex.I) Complex.I - A Complex.I - t • B Complex.I) t := by
      intro t ht
      have hx : M ≤ (((t : ℂ) * Complex.I)).im := by simpa using ht
      have h1 := (hd _ hx).hasFDerivAt.comp_hasDerivAt t (hγ t)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have := (h1.sub ((hasDerivAt_id t).smul_const (A Complex.I))).sub (h2.smul_const (B Complex.I))
      refine this.congr_deriv ?_
      simp
    have hb : ∀ t ∈ Set.Ico y (y + 1), ‖fderiv ℝ F ((t : ℂ) * Complex.I) Complex.I - A Complex.I -
        t • B Complex.I‖ ≤ (E' / M) * Real.exp (-c' * y) := by
      intro t ht
      have htM : M ≤ t := hy.trans ht.1
      have hx : M ≤ (((t : ℂ) * Complex.I)).im := by simpa using htM
      have := hG' _ hx
      have him : (((t : ℂ) * Complex.I)).im = t := by simp
      rw [him] at this
      refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left (hmono c' hc' y t ht.1)
        (by positivity)))
      have := (ContinuousLinearMap.le_opNorm (fderiv ℝ F ((t : ℂ) * Complex.I) - A - t • B) Complex.I)
      simp only [Complex.norm_I, mul_one] at this
      refine le_trans (le_of_eq ?_) this
      simp
    have hcont : ContinuousOn ψ (Set.Icc y (y + 1)) := fun t ht =>
      (hder t (hy.trans ht.1)).continuousAt.continuousWithinAt
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
      (fun t ht => (hder t (hy.trans ht.1)).hasDerivWithinAt) hb (y + 1)
      ⟨by linarith, le_rfl⟩
    have e1 := hF (((y + 1 : ℝ) : ℂ) * Complex.I) (by simpa using hy.trans (by linarith))
    have e0 := hF (((y : ℝ) : ℂ) * Complex.I) (by simpa using hy)
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero] at e1 e0
    have hexp : Real.exp (-c * (y + 1)) ≤ Real.exp (-c * y) := hmono c hc y (y + 1) (by linarith)
    have hw' : (Kb - A Complex.I - (1 / 2 : ℂ) * B Complex.I) + (y : ℂ) * (-B Complex.I) =
        (ψ (y + 1) - ψ y) - ((F (((y + 1 : ℝ) : ℂ) * Complex.I) - Ka - ((y + 1 : ℝ) : ℂ) * Kb) -
        (F (((y : ℝ) : ℂ) * Complex.I) - Ka - (y : ℂ) * Kb)) := by
      simp only [ψ, Complex.real_smul]; push_cast; ring
    rw [hw']
    have n1 := norm_sub_le (ψ (y + 1) - ψ y) ((F (((y + 1 : ℝ) : ℂ) * Complex.I) - Ka - ((y + 1 : ℝ) : ℂ) * Kb) -
        (F (((y : ℝ) : ℂ) * Complex.I) - Ka - (y : ℂ) * Kb))
    have n2 := norm_sub_le (F (((y + 1 : ℝ) : ℂ) * Complex.I) - Ka - ((y + 1 : ℝ) : ℂ) * Kb)
        (F (((y : ℝ) : ℂ) * Complex.I) - Ka - (y : ℂ) * Kb)
    have : (y + 1 - y) = 1 := by ring
    rw [this, mul_one] at key
    have := mul_le_mul_of_nonneg_left hexp hE
    push_cast at e1 n1 n2 ⊢
    linarith

end DirichletWeylBound.POS
