module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2AFEWeightDerivative

open Complex MeasureTheory Filter Set
open scoped Topology

/-- The falling-factorial multiplier for ordinary Mellin-variable derivatives. -/
noncomputable def multiplier (k : ℕ) (z : ℂ) : ℂ :=
  ∏ r ∈ Finset.range k, (-z - (r : ℂ))

noncomputable def lineConstant (k : ℕ) (c : ℝ) : ℝ :=
  ∏ r ∈ Finset.range k, (1 + |c| + (r : ℝ))

/-- The formal k-th integrand; its equality to actual derivatives is proved below. -/
noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    (t y : ℝ) (z : ℂ) : ℂ :=
  multiplier k z * (y : ℂ) ^ (-z - (k : ℂ)) * GL2AFEWeight.integrand χ j t 1 z

noncomputable def lineDerivative {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    (t c y : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, integrand χ j k t y (AFEWeight.line c v)

theorem multiplier_zero (z : ℂ) : multiplier 0 z = 1 := by simp [multiplier]

theorem multiplier_succ (k : ℕ) (z : ℂ) :
    multiplier (k + 1) z = multiplier k z * (-z - (k : ℂ)) := by
  simp only [multiplier, Finset.prod_range_succ]

theorem differentiable_multiplier (k : ℕ) : Differentiable ℂ (multiplier k) := by
  unfold multiplier
  fun_prop

theorem lineConstant_pos (k : ℕ) (c : ℝ) : 0 < lineConstant k c := by
  unfold lineConstant
  exact Finset.prod_pos fun r _ => by positivity

theorem norm_multiplier_line_le (k : ℕ) (c v : ℝ) :
    ‖multiplier k (AFEWeight.line c v)‖ ≤ lineConstant k c * (1 + |v|) ^ k := by
  induction k with
  | zero => simp [multiplier, lineConstant]
  | succ k ih =>
    have hz : ‖AFEWeight.line c v‖ ≤ |c| + |v| := by
      simpa [AFEWeight.line] using norm_add_le (c : ℂ) ((v : ℂ) * I)
    have hf : ‖-AFEWeight.line c v - (k : ℂ)‖ ≤ (1 + |c| + (k : ℝ)) * (1 + |v|) := by
      calc
        _ ≤ ‖AFEWeight.line c v‖ + (k : ℝ) := by simpa using norm_sub_le (-AFEWeight.line c v) (k : ℂ)
        _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg v),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg v), abs_nonneg v]
    rw [multiplier_succ, norm_mul]
    calc
      _ ≤ (lineConstant k c * (1 + |v|) ^ k) * ((1 + |c| + (k : ℝ)) * (1 + |v|)) :=
        mul_le_mul ih hf (norm_nonneg _) (by have := (lineConstant_pos k c).le; positivity)
      _ = _ := by simp only [lineConstant, Finset.prod_range_succ, pow_succ]; ring

/-- Separation of the positive real Mellin variable from the fixed Gamma kernel. -/
theorem base_integrand_factor {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (t y : ℝ) (z : ℂ) :
    GL2AFEWeight.integrand χ j t y z = (y : ℂ) ^ (-z) * GL2AFEWeight.integrand χ j t 1 z := by
  simp only [GL2AFEWeight.integrand, Complex.ofReal_one, Complex.one_cpow, one_mul]
  ring

theorem integrand_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (t y : ℝ) (z : ℂ) : integrand χ j 0 t y z = GL2AFEWeight.integrand χ j t y z := by
  simp only [integrand, multiplier_zero, Nat.cast_zero, sub_zero, one_mul]
  exact (base_integrand_factor χ j t y z).symm

theorem continuous_line_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (t : ℝ)
    {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (fun v : ℝ => integrand χ j k t y (AFEWeight.line c v)) := by
  have hm : Continuous (fun v : ℝ => multiplier k (AFEWeight.line c v)) :=
    (differentiable_multiplier k).continuous.comp (by unfold AFEWeight.line; fun_prop)
  have hp : Continuous (fun v : ℝ => (y : ℂ) ^ (-AFEWeight.line c v - (k : ℂ))) := by
    apply Continuous.const_cpow
    · unfold AFEWeight.line
      fun_prop
    · exact Or.inl (by exact_mod_cast hy.ne')
  exact (hm.mul hp).mul (GL2AFEWeight.continuous_line_integrand χ j t (by norm_num) hc)

theorem norm_integrand_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    ‖integrand χ j k t y (AFEWeight.line c v)‖ =
      ‖multiplier k (AFEWeight.line c v)‖ * y ^ (-c - (k : ℝ)) *
        ‖GL2AFEWeight.integrand χ j t 1 (AFEWeight.line c v)‖ := by
  rw [integrand, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp [AFEWeight.line]

/-- One fixed line has a majorant uniform over every positive Mellin variable. -/
theorem exists_line_majorant {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (y : ℝ), 0 < y → ∀ v : ℝ,
      ‖integrand χ j k t y (AFEWeight.line c v)‖ ≤
        A * lineConstant k c * y ^ (-c - (k : ℝ)) * GL2AFEWeight.envelope j k v := by
  obtain ⟨A, hA, hb⟩ := GL2AFEWeight.exists_strip_majorant χ j hj t
    (y := 1) (by norm_num) hc le_rfl
  refine ⟨A, hA, ?_⟩
  intro k y hy v
  rw [norm_integrand_line χ j k t hy]
  have hK := (lineConstant_pos k c).le
  calc
    _ ≤ (lineConstant k c * (1 + |v|) ^ k) * y ^ (-c - (k : ℝ)) *
        (A * GL2AFEWeight.envelope j 0 v) := by
      gcongr
      · exact norm_multiplier_line_le k c v
      · exact hb c ⟨le_rfl, le_rfl⟩ v
    _ = _ := by simp only [GL2AFEWeight.envelope, pow_zero, one_mul]; ring

theorem integrable_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun v : ℝ => integrand χ j k t y (AFEWeight.line c v)) := by
  obtain ⟨A, hA, hb⟩ := exists_line_majorant χ j hj t hc
  apply ((GL2AFEWeight.integrable_envelope j k hj).const_mul
    (A * lineConstant k c * y ^ (-c - (k : ℝ)))).mono'
    (continuous_line_integrand χ j k t hy hc).aestronglyMeasurable
  exact Eventually.of_forall (hb k y hy)

/-- The formal successive integrands are actual pointwise ordinary derivatives in y. -/
theorem hasDerivAt_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun y : ℝ => integrand χ j k t y z) (integrand χ j (k + 1) t y z) y := by
  have he : -z - (k : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [sub_re, neg_re, natCast_re, zero_re] at hr
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hp := hasDerivAt_ofReal_cpow_const hy.ne' he
  refine ((hp.const_mul (multiplier k z)).mul_const
    (GL2AFEWeight.integrand χ j t 1 z)).congr_deriv ?_
  · simp only [integrand, multiplier_succ, Nat.cast_add, Nat.cast_one]
    rw [show -z - (k : ℂ) - 1 = -z - ((k : ℂ) + 1) by ring]
    ring

/-- The local Gaussian bound justifies actual differentiation under the infinite integral. -/
theorem hasDerivAt_lineDerivative {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (lineDerivative χ j k t c) (lineDerivative χ j (k + 1) t c y) y := by
  obtain ⟨A, hA, hb⟩ := exists_line_majorant χ j hj t hc
  have hnhds : Ioi (y / 2) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable
      (fun v : ℝ => integrand χ j k t x (AFEWeight.line c v)) volume := by
    filter_upwards [hnhds] with x hx
    exact (continuous_line_integrand χ j k t (by change y / 2 < x at hx; linarith) hc).aestronglyMeasurable
  have hdom : ∀ᵐ v : ℝ, ∀ x ∈ Ioi (y / 2),
      ‖integrand χ j (k + 1) t x (AFEWeight.line c v)‖ ≤
        (A * lineConstant (k + 1) c * (y / 2) ^ (-c - ((k + 1 : ℕ) : ℝ))) *
          GL2AFEWeight.envelope j (k + 1) v := by
    apply Eventually.of_forall
    intro v x hx
    have hx0 : 0 < x := by change y / 2 < x at hx; linarith
    have hr : x ^ (-c - ((k + 1 : ℕ) : ℝ)) ≤ (y / 2) ^ (-c - ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hx)
        (by have := Nat.cast_nonneg (α := ℝ) (k + 1); linarith)
    exact (hb (k + 1) x hx0 v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by have := (lineConstant_pos (k + 1) c).le; positivity))
        (GL2AFEWeight.envelope_nonneg j (k + 1) v))
  have hderiv : ∀ᵐ v : ℝ, ∀ x ∈ Ioi (y / 2),
      HasDerivAt (fun x : ℝ => integrand χ j k t x (AFEWeight.line c v))
        (integrand χ j (k + 1) t x (AFEWeight.line c v)) x := by
    apply Eventually.of_forall
    intro v x hx
    exact hasDerivAt_integrand χ j k t (by change y / 2 < x at hx; linarith)
      (by simpa [AFEWeight.line] using hc)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hmeas
    (integrable_line χ j hj k t hy hc)
    (continuous_line_integrand χ j (k + 1) t hy hc).aestronglyMeasurable hdom
    ((GL2AFEWeight.integrable_envelope j (k + 1) hj).const_mul _) hderiv
  exact hi.2.const_mul (((2 * Real.pi)⁻¹ : ℝ) : ℂ)

theorem lineDerivative_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    lineDerivative χ j 0 t c y = GL2AFEWeight.weight χ j t y := by
  rw [lineDerivative, GL2AFEWeight.weight_eq_line χ j hj t hy hc]
  simp only [integrand_zero, VerticalContour.verticalIntegral, AFEWeight.line]

/-- The Mellin formula is the actual iterated ordinary derivative on every positive line. -/
theorem iteratedDeriv_eq_lineDerivative {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    iteratedDeriv k (GL2AFEWeight.weight χ j t) y = lineDerivative χ j k t c y := by
  induction k generalizing y with
  | zero => simpa only [iteratedDeriv_zero] using (lineDerivative_zero χ j hj t hc hy).symm
  | succ k ih =>
    have heq : iteratedDeriv k (GL2AFEWeight.weight χ j t) =ᶠ[𝓝 y] lineDerivative χ j k t c := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (hasDerivAt_lineDerivative χ j hj k t hc hy).deriv

theorem contDiffOn_lineDerivative {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {c : ℝ} (hc : 0 < c) (n k : ℕ) :
    ContDiffOn ℝ n (lineDerivative χ j k t c) (Ioi 0) := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro y hy
    exact (hasDerivAt_lineDerivative χ j hj k t hc hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, by simp, ?_⟩
    · intro y hy
      exact (hasDerivAt_lineDerivative χ j hj k t hc hy).differentiableAt.differentiableWithinAt
    · apply (ih (k + 1)).congr
      intro y hy
      exact (hasDerivAt_lineDerivative χ j hj k t hc hy).deriv

/-- The actual paired Mellin weight is smooth on the positive real axis. -/
theorem contDiffOn_weight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (GL2AFEWeight.weight χ j t) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  apply (contDiffOn_lineDerivative χ j hj t (c := 2) (by norm_num) n 0).congr
  intro y hy
  exact (lineDerivative_zero χ j hj t (by norm_num) hy).symm

/-- Multiplication by y^k removes exactly the normalization of the ordinary derivative. -/
theorem norm_integrand_scaled {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    y ^ k * ‖integrand χ j k t y (AFEWeight.line c v)‖ =
      ‖multiplier k (AFEWeight.line c v)‖ * ‖GL2AFEWeight.integrand χ j t y (AFEWeight.line c v)‖ := by
  have hs : y ^ k * y ^ (-c - (k : ℝ)) = y ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy]
    congr 1
    ring
  rw [norm_integrand_line χ j k t hy]
  calc
    _ = ‖multiplier k (AFEWeight.line c v)‖ * (y ^ k * y ^ (-c - (k : ℝ))) *
        ‖GL2AFEWeight.integrand χ j t 1 (AFEWeight.line c v)‖ := by ring
    _ = _ := by
      rw [hs, base_integrand_factor χ j t y, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp [AFEWeight.line, mul_assoc]

/-- Integrate a bound for the normalized derivative integrand. -/
theorem norm_lineDerivative_le_of_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k n : ℕ) (t c : ℝ) {y A : ℝ} (hy : 0 < y)
    (hb : ∀ v : ℝ, y ^ k * ‖integrand χ j k t y (AFEWeight.line c v)‖ ≤ A * GL2AFEWeight.envelope j n v) :
    y ^ k * ‖lineDerivative χ j k t c y‖ ≤
      (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, GL2AFEWeight.envelope j n v) := by
  have hint : ‖∫ v : ℝ, (y : ℂ) ^ k * integrand χ j k t y (AFEWeight.line c v)‖ ≤
      A * (∫ v : ℝ, GL2AFEWeight.envelope j n v) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((GL2AFEWeight.integrable_envelope j n hj).const_mul A)
    exact Eventually.of_forall fun v => by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] using hb v
  rw [integral_const_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] at hint
  rw [lineDerivative, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  calc
    _ = (2 * Real.pi)⁻¹ * (y ^ k * ‖∫ v : ℝ, integrand χ j k t y (AFEWeight.line c v)‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

/-- A paired Gamma shift bounds the actual normalized k-th ordinary derivative. -/
theorem norm_iteratedDeriv_le_of_pair_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {y c C μ : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hC : 0 ≤ C) (n : ℕ)
    (hpair : ∀ v : ℝ, ‖GL2AFEWeight.pairRatio χ t (AFEWeight.line c v)‖ ^ j ≤
      C * (1 + |t|) ^ μ * (1 + |v|) ^ n * Real.exp (12 * (j : ℝ) * |v|)) :
    y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
      ((2 * Real.pi)⁻¹ * (lineConstant k c * C * Real.exp (2 * (j : ℝ) * c ^ 2) / c) *
        (|∫ v : ℝ, GL2AFEWeight.envelope j (n + k) v| + 1)) * (1 + |t|) ^ μ * y ^ (-c) := by
  let A : ℝ := lineConstant k c * y ^ (-c) * C * (1 + |t|) ^ μ *
    Real.exp (2 * (j : ℝ) * c ^ 2) / c
  have hK := (lineConstant_pos k c).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb (v : ℝ) : y ^ k * ‖integrand χ j k t y (AFEWeight.line c v)‖ ≤
      A * GL2AFEWeight.envelope j (n + k) v := by
    rw [norm_integrand_scaled χ j k t hy]
    have hg := GL2AFEWeight.norm_integrand_le_of_pair_bound χ j t hy hc
      (B := C * (1 + |t|) ^ μ * (1 + |v|) ^ n * Real.exp (12 * (j : ℝ) * |v|))
      (by positivity) v (hpair v)
    calc
      _ ≤ (lineConstant k c * (1 + |v|) ^ k) *
          (y ^ (-c) * (C * (1 + |t|) ^ μ * (1 + |v|) ^ n * Real.exp (12 * (j : ℝ) * |v|)) *
            Real.exp (2 * (j : ℝ) * c ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / c) :=
        mul_le_mul (norm_multiplier_line_le k c v) hg (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp [A, GL2AFEWeight.envelope]
        rw [pow_add, sub_eq_add_neg, Real.exp_add]
        simp only [neg_mul]
        ring
  rw [iteratedDeriv_eq_lineDerivative χ j hj k t hc hy]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, GL2AFEWeight.envelope j (n + k) v) :=
      norm_lineDerivative_le_of_bound χ j hj k (n + k) t c hy hb
    _ ≤ (2 * Real.pi)⁻¹ * A * (|∫ v : ℝ, GL2AFEWeight.envelope j (n + k) v| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [le_abs_self (∫ v : ℝ, GL2AFEWeight.envelope j (n + k) v)]
    _ = _ := by dsimp [A]; ring

/-- Uniform arbitrary right-line decay for every actual ordinary derivative. -/
theorem exists_iteratedDeriv_decay (j : ℕ) (hj : 1 ≤ j) (k m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
        C * (1 + |t|) ^ (2 * j * m) * y ^ (-(2 * (m : ℝ))) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_integer_shift m
  have hc : 0 < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hK := lineConstant_pos k (2 * (m : ℝ))
  refine ⟨(2 * Real.pi)⁻¹ * (lineConstant k (2 * (m : ℝ)) * C ^ (2 * j) *
    Real.exp (2 * (j : ℝ) * (2 * (m : ℝ)) ^ 2) / (2 * (m : ℝ))) *
      (|∫ v : ℝ, GL2AFEWeight.envelope j (2 * j * m + k) v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hb (u v : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line (2 * (m : ℝ)) v)‖ ≤
      C * (1 + |u|) ^ (m : ℝ) * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have harg : AFEWeight.criticalPoint u + AFEWeight.line (2 * (m : ℝ)) v =
        1 / 2 + I * u + ((2 * m : ℕ) : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      push_cast
      ring
    rw [harg, Real.rpow_natCast]
    exact hshift q χ u v
  have h := norm_iteratedDeriv_le_of_pair_shift χ j hj k t hy hc (by positivity : 0 ≤ C ^ (2 * j))
    (2 * j * m) (GL2AFEWeight.pair_shift_of_gamma_shift χ j m t hC.le hb)
  have he : (m : ℝ) * ((2 * j : ℕ) : ℝ) = ((2 * j * m : ℕ) : ℝ) := by push_cast; ring
  simpa only [he, Real.rpow_natCast] using h

/-- All normalized ordinary derivatives retain the small-line height exponent jδ. -/
theorem exists_iteratedDeriv_small_line (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
        C * (1 + |t|) ^ ((j : ℝ) * δ) * y ^ (-δ) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_small_shift
  have hK := lineConstant_pos k δ
  refine ⟨(2 * Real.pi)⁻¹ * (lineConstant k δ * C ^ (2 * j) *
    Real.exp (2 * (j : ℝ) * δ ^ 2) / δ) *
      (|∫ v : ℝ, GL2AFEWeight.envelope j k v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hb (u v : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line δ v)‖ ≤
      C * (1 + |u|) ^ (δ / 2) * (1 + |v|) ^ 0 * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have harg : AFEWeight.criticalPoint u + AFEWeight.line δ v = 1 / 2 + I * u + (δ : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      ring
    rw [harg, pow_zero, mul_one]
    exact hshift q χ δ u v hδ.le hδ'
  have h := norm_iteratedDeriv_le_of_pair_shift χ j hj k t hy hδ (by positivity : 0 ≤ C ^ (2 * j))
    (2 * j * 0) (GL2AFEWeight.pair_shift_of_gamma_shift χ j 0 t hC.le hb)
  have he : δ / 2 * ((2 * j : ℕ) : ℝ) = (j : ℝ) * δ := by push_cast; ring
  simpa only [he, mul_zero, zero_add] using h

end DirichletWeylBound.GL2AFEWeightDerivative
