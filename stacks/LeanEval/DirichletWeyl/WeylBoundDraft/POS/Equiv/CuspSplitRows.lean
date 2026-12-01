module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSelectedDilation
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitGauss

set_option maxSynthPendingDepth 3

/-!
# Row estimates for the cusp split

Explicit formulas and norm bounds for the (even / odd) test functions along a lattice line
`n₂ ↦ (P₀, A + n₂ m, P₂)` in the isotropic direction `e = (0,1,0)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane Complex
open scoped SchwartzMap

/-- The test function of parity `ε` (`false`: the Gaussian, `true`: the odd polynomial times the Gaussian). -/
def testFn : Bool → ℍ → ℍ → 𝓢((Fin 3 → ℝ), ℂ)
  | false => TernaryThetaSchwartz.gaussian
  | true => TernaryThetaOddSchwartz.test

/-- The normalisation `√Im τ` (even) resp. `(Im τ)^{3/2}` (odd) in front of the theta sum. -/
def nrm : Bool → ℍ → ℝ
  | false, τ => Real.sqrt τ.im
  | true, τ => τ.im ^ (3 / 2 : ℝ)

/-- The polynomial weight of the test function: `1` (even), `|negative z w|` (odd). -/
def polyWt (ε : Bool) (z : ℍ) (w : Fin 3 → ℝ) : ℝ :=
  if ε then |TernaryThetaOddSchwartz.negative z w| else 1

lemma testFn_apply (ε : Bool) (z τ : ℍ) (w : Fin 3 → ℝ) :
    testFn ε z τ w = (if ε then ((TernaryThetaOddSchwartz.negative z w : ℝ) : ℂ) else 1) *
      TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im w := by
  cases ε
  · simp [testFn, TernaryThetaSchwartz.gaussian_apply]
  · simp [testFn, TernaryThetaOddSchwartz.test_apply]

lemma norm_scalarTerm (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    ‖TernaryThetaPartialDerivatives.scalarTerm z u v w‖ =
      Real.exp (-(2 * Real.pi * v) * TernaryThetaMajorant.majorant z w) := by
  unfold TernaryThetaPartialDerivatives.scalarTerm TernaryThetaPartialDerivatives.uFactor
    TernaryThetaPartialDerivatives.vFactor
  have : (((2 * Real.pi * TernaryTraceZero.quadratic w : ℝ) : ℂ) * Complex.I) * (u : ℂ) +
      ((-(2 * Real.pi) * TernaryThetaMajorant.majorant z w : ℝ) : ℂ) * (v : ℂ) =
      ((-(2 * Real.pi * v) * TernaryThetaMajorant.majorant z w : ℝ) : ℂ) +
        ((2 * Real.pi * TernaryTraceZero.quadratic w * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp]; simp

lemma norm_testFn (ε : Bool) (z τ : ℍ) (w : Fin 3 → ℝ) :
    ‖testFn ε z τ w‖ = polyWt ε z w *
      Real.exp (-(2 * Real.pi * τ.im) * TernaryThetaMajorant.majorant z w) := by
  rw [testFn_apply, norm_mul, norm_scalarTerm]
  cases ε <;> simp [polyWt]

/-- Summability and the uniform bound for a one-dimensional Gaussian along a shifted line (`a m² ≤ 1`). -/
lemma gauss_line {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a * m ^ 2 ≤ 1) (s : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * a * (s + k * m) ^ 2)) ∧
      ∑' k : ℤ, Real.exp (-Real.pi * a * (s + k * m) ^ 2) ≤ 4 / (m * Real.sqrt a) := by
  refine ⟨?_, ?_⟩
  · have := (tsum_sep_gauss (fun k : ℤ => s + k * m) (fun _ => (0 : ℝ)) (a := Real.pi * a) (b := 1)
      (e := m) (d := 1) (by positivity) one_pos hm one_pos (by
        intro i j hij
        right
        refine ⟨rfl, ?_⟩
        have : (s + i * m) - (s + j * m) = ((i - j : ℤ) : ℝ) * m := by push_cast; ring
        rw [this, abs_mul, abs_of_pos hm]
        have : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
        nlinarith)).1
    refine this.congr fun k => ?_
    congr 1; ring
  · have h := poisson_even ha hm ham s
    have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have h1 : 3 / (m * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)) ≤ 3 / (m * Real.sqrt a) := by
      have : Real.exp (-Real.pi / (a * m ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 < a * m ^ 2 := by positivity
        have := div_pos Real.pi_pos this
        rw [neg_div]; linarith
      calc _ ≤ 3 / (m * Real.sqrt a) * 1 := by gcongr
        _ = _ := mul_one _
    have := (abs_le.mp (h.trans h1)).2
    have e : 4 / (m * Real.sqrt a) = 1 / (m * Real.sqrt a) + 3 / (m * Real.sqrt a) := by ring
    linarith

lemma abs_mul_exp_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |t| * Real.exp (-(Real.pi * a / 2) * t ^ 2) ≤ 1 / Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  set X := Real.sqrt a * |t| with hX
  have hX2 : X ^ 2 = a * t ^ 2 := by rw [hX, mul_pow, hsq, sq_abs]
  have h1 : X ≤ Real.exp (X ^ 2 / 2) := by
    have := Real.add_one_le_exp (X ^ 2 / 2)
    nlinarith [sq_nonneg (X - 1)]
  have h2 : Real.exp (-(Real.pi * a / 2) * t ^ 2) ≤ Real.exp (-(X ^ 2 / 2)) := by
    apply Real.exp_le_exp.mpr
    rw [hX2]
    nlinarith [sq_nonneg t, mul_nonneg ha.le (sq_nonneg t), Real.pi_gt_three]
  have h3 : X * Real.exp (-(X ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1
  rw [le_div_iff₀ hs]
  calc |t| * Real.exp (-(Real.pi * a / 2) * t ^ 2) * Real.sqrt a
      = X * Real.exp (-(Real.pi * a / 2) * t ^ 2) := by rw [hX]; ring
    _ ≤ X * Real.exp (-(X ^ 2 / 2)) := by gcongr
    _ ≤ 1 := h3

lemma majorant_row (z : ℍ) (P0 A P2 m : ℝ) (k : ℤ) :
    TernaryThetaMajorant.majorant z ![P0, A + k * m, P2] =
      (P0 - z.re * P2) ^ 2 + (A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) ^ 2 / (2 * z.im ^ 2) +
        z.im ^ 2 * P2 ^ 2 / 2 := by
  rw [TernaryThetaCoordinates.majorant_coordinates]
  simp
  ring

lemma polyWt_row (ε : Bool) (z : ℍ) (P0 A P2 m : ℝ) (k : ℤ) :
    polyWt ε z ![P0, A + k * m, P2] =
      if ε then |(A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) / z.im - z.im * P2| else 1 := by
  unfold polyWt
  rw [TernaryThetaOddSchwartz.negative_formula]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> first | rfl | (congr 2; ring)

/-- Row decomposition of the norm of the test function. -/
lemma norm_testFn_row (ε : Bool) (z τ : ℍ) (P0 A P2 m : ℝ) (k : ℤ) :
    ‖testFn ε z τ ![P0, A + k * m, P2]‖ =
      (if ε then |(A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) / z.im - z.im * P2| else 1) *
        (Real.exp (-(2 * Real.pi * τ.im) * (P0 - z.re * P2) ^ 2) *
          Real.exp (-(Real.pi * τ.im * z.im ^ 2) * P2 ^ 2)) *
        Real.exp (-Real.pi * (τ.im / z.im ^ 2) * (A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) ^ 2) := by
  rw [norm_testFn, polyWt_row, majorant_row]
  have hy : z.im ≠ 0 := z.im_pos.ne'
  have e : Real.exp (-(2 * Real.pi * τ.im) * ((P0 - z.re * P2) ^ 2 +
        (A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) ^ 2 / (2 * z.im ^ 2) + z.im ^ 2 * P2 ^ 2 / 2)) =
      Real.exp (-(2 * Real.pi * τ.im) * (P0 - z.re * P2) ^ 2) *
          Real.exp (-(Real.pi * τ.im * z.im ^ 2) * P2 ^ 2) *
        Real.exp (-Real.pi * (τ.im / z.im ^ 2) * (A + 2 * z.re * P0 - z.re ^ 2 * P2 + k * m) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e]
  ring

lemma inv_sqrt_le {a y : ℝ} (hy : 0 < y) (ha : 1 / (4 * y ^ 2) ≤ a) : 1 / Real.sqrt a ≤ 2 * y := by
  have h : 1 / (2 * y) ≤ Real.sqrt a := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]; convert ha using 1; ring
  have h0 : 0 < 1 / (2 * y) := by positivity
  calc 1 / Real.sqrt a ≤ 1 / (1 / (2 * y)) := one_div_le_one_div_of_le h0 h
    _ = 2 * y := by field_simp

/-- **Row bound.**  The `n₂`-line `k ↦ (P₀, A + k m, P₂)` carries a summable family of norms of total size
`≲ (y/m) e^{-2πv(P₀ - xP₂)²} e^{-(π v y²/2) P₂²}`. -/
lemma row_bound {m : ℝ} (hm : 0 < m) (ε : Bool) (z τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im) (hvy : τ.im ≤ z.im)
    (hy : 1 ≤ z.im) (hmy : m ^ 2 ≤ z.im) (A P0 P2 : ℝ) :
    Summable (fun k : ℤ => ‖testFn ε z τ ![P0, A + k * m, P2]‖) ∧
      ∑' k : ℤ, ‖testFn ε z τ ![P0, A + k * m, P2]‖ ≤
        (50 / m) * z.im * (Real.exp (-(2 * Real.pi * τ.im) * (P0 - z.re * P2) ^ 2) *
          Real.exp (-(Real.pi * τ.im * z.im ^ 2 / 2) * P2 ^ 2)) := by
  have hy0 : 0 < z.im := z.im_pos
  have hv0 : 1 / 4 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hv00 : 0 < τ.im := by linarith
  set x := z.re
  set y := z.im
  set v := τ.im
  set a := v / y ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have ha4 : 1 / (4 * y ^ 2) ≤ a := by
    rw [ha_def, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg y]
  have ham : a * m ^ 2 ≤ 1 := by
    rw [ha_def, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hia : 1 / Real.sqrt a ≤ 2 * y := inv_sqrt_le hy0 ha4
  set S := A + 2 * x * P0 - x ^ 2 * P2 with hS
  set E1 := Real.exp (-(2 * Real.pi * v) * (P0 - x * P2) ^ 2) with hE1
  set E2 := Real.exp (-(Real.pi * v * y ^ 2) * P2 ^ 2) with hE2
  set E3 := Real.exp (-(Real.pi * v * y ^ 2 / 2) * P2 ^ 2) with hE3
  have hE1p : 0 < E1 := Real.exp_pos _
  have hE2p : 0 < E2 := Real.exp_pos _
  have hE3p : 0 < E3 := Real.exp_pos _
  have hE2le : E2 ≤ E3 := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hv00.le) (sq_nonneg (y * P2))]
  have hsa := gauss_line ha hm ham S
  have h4 : 4 / (m * Real.sqrt a) ≤ 8 * y / m := by
    have : 4 / (m * Real.sqrt a) = 4 / m * (1 / Real.sqrt a) := by field_simp
    rw [this]
    calc 4 / m * (1 / Real.sqrt a) ≤ 4 / m * (2 * y) := by gcongr
      _ = 8 * y / m := by ring
  cases ε
  · have hn : ∀ k : ℤ, ‖testFn false z τ ![P0, A + k * m, P2]‖ =
        (E1 * E2) * Real.exp (-Real.pi * a * (S + k * m) ^ 2) := by
      intro k
      rw [norm_testFn_row]
      simp only [Bool.false_eq_true, if_false, one_mul]
      rfl
    simp_rw [hn]
    refine ⟨hsa.1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    calc E1 * E2 * ∑' k : ℤ, Real.exp (-Real.pi * a * (S + k * m) ^ 2)
        ≤ E1 * E3 * (8 * y / m) := by
          have := hsa.2.trans h4
          gcongr
      _ ≤ _ := by
          have : 8 * y / m ≤ 50 / m * y := by
            calc 8 * y / m = 8 / m * y := by ring
              _ ≤ 50 / m * y := by gcongr; norm_num
          calc E1 * E3 * (8 * y / m) ≤ E1 * E3 * (50 / m * y) := by gcongr
            _ = _ := by ring
  · have hn : ∀ k : ℤ, ‖testFn true z τ ![P0, A + k * m, P2]‖ =
        |(S + k * m) / y - y * P2| * (E1 * E2) * Real.exp (-Real.pi * a * (S + k * m) ^ 2) := by
      intro k
      rw [norm_testFn_row]
      simp only [if_true]
      rfl
    -- pointwise majorant
    have hQ : ∀ k : ℤ, |(S + k * m)| * Real.exp (-Real.pi * a * (S + k * m) ^ 2) ≤
        (1 / Real.sqrt a) * Real.exp (-Real.pi * (a / 2) * (S + k * m) ^ 2) := by
      intro k
      have h1 := abs_mul_exp_le ha (S + k * m)
      have e : Real.exp (-Real.pi * a * (S + k * m) ^ 2) =
          Real.exp (-(Real.pi * a / 2) * (S + k * m) ^ 2) *
            Real.exp (-Real.pi * (a / 2) * (S + k * m) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hP : y * |P2| * E2 ≤ 2 * E3 := by
      have h1 := abs_mul_exp_le (a := v * y ^ 2) (by positivity) P2
      have hs : y / 2 ≤ Real.sqrt (v * y ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.mpr hv0) (sq_nonneg y)])
      have hs' : 1 / Real.sqrt (v * y ^ 2) ≤ 2 / y := by
        calc 1 / Real.sqrt (v * y ^ 2) ≤ 1 / (y / 2) := one_div_le_one_div_of_le (by positivity) hs
          _ = 2 / y := by field_simp
      have e3 : Real.exp (-(Real.pi * (v * y ^ 2) / 2) * P2 ^ 2) = E3 := by
        rw [hE3]; congr 1; ring
      rw [e3] at h1
      have e2 : E2 = E3 * E3 := by
        rw [hE2, hE3, ← Real.exp_add]; congr 1; ring
      calc y * |P2| * E2 = y * (|P2| * E3) * E3 := by rw [e2]; ring
        _ ≤ y * (2 / y) * E3 := by
            gcongr
            exact h1.trans hs'
        _ = 2 * E3 := by field_simp
    have ha2 : 0 < a / 2 := by positivity
    have ham2 : a / 2 * m ^ 2 ≤ 1 := by nlinarith [sq_nonneg m]
    have hsa2 := gauss_line ha2 hm ham2 S
    have hia2 : 1 / Real.sqrt (a / 2) ≤ 2 * (2 * y) := inv_sqrt_le (by positivity) (by
      have : 1 / (4 * (2 * y) ^ 2) = 1 / (16 * y ^ 2) := by ring
      rw [this]
      have : 1 / (16 * y ^ 2) ≤ 1 / (8 * y ^ 2) := by gcongr; norm_num
      have h8 : 1 / (8 * y ^ 2) = (1 / (4 * y ^ 2)) / 2 := by field_simp; ring
      linarith)
    have h4' : 4 / (m * Real.sqrt (a / 2)) ≤ 16 * y / m := by
      have : 4 / (m * Real.sqrt (a / 2)) = 4 / m * (1 / Real.sqrt (a / 2)) := by field_simp
      rw [this]
      calc 4 / m * (1 / Real.sqrt (a / 2)) ≤ 4 / m * (2 * (2 * y)) := by gcongr
        _ = 16 * y / m := by ring
    set G : ℤ → ℝ := fun k => Real.exp (-Real.pi * a * (S + k * m) ^ 2) with hG
    set H : ℤ → ℝ := fun k => Real.exp (-Real.pi * (a / 2) * (S + k * m) ^ 2) with hH
    have hGn : ∀ k, 0 ≤ G k := fun k => (Real.exp_pos _).le
    have hHn : ∀ k, 0 ≤ H k := fun k => (Real.exp_pos _).le
    have hmaj : ∀ k : ℤ, ‖testFn true z τ ![P0, A + k * m, P2]‖ ≤
        (E1 * E3 * ((1 / y) * (1 / Real.sqrt a))) * H k + (2 * E1 * E3) * G k := by
      intro k
      rw [hn]
      have hab : |(S + k * m) / y - y * P2| ≤ |S + k * m| / y + y * |P2| := by
        calc _ ≤ |(S + k * m) / y| + |y * P2| := abs_sub _ _
          _ = _ := by rw [abs_div, abs_of_pos hy0, abs_mul, abs_of_pos hy0]
      have hq := hQ k
      have hGk := hGn k
      calc |(S + k * m) / y - y * P2| * (E1 * E2) * G k
          ≤ (|S + k * m| / y + y * |P2|) * (E1 * E2) * G k := by gcongr
        _ = (1 / y) * (|S + k * m| * G k) * (E1 * E2) + (y * |P2| * E2) * E1 * G k := by
            field_simp
        _ ≤ (1 / y) * ((1 / Real.sqrt a) * H k) * (E1 * E3) + (2 * E3) * E1 * G k := by
            gcongr
        _ = _ := by ring
    have hsH : Summable H := hsa2.1
    have hsG : Summable G := hsa.1
    have hsm : Summable (fun k : ℤ => (E1 * E3 * ((1 / y) * (1 / Real.sqrt a))) * H k + (2 * E1 * E3) * G k) :=
      (hsH.mul_left _).add (hsG.mul_left _)
    refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj hsm, ?_⟩
    refine (Summable.tsum_le_tsum hmaj (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj hsm) hsm).trans ?_
    rw [Summable.tsum_add (hsH.mul_left _) (hsG.mul_left _), tsum_mul_left, tsum_mul_left]
    have hH' : ∑' k, H k ≤ 16 * y / m := hsa2.2.trans h4'
    have hG' : ∑' k, G k ≤ 8 * y / m := hsa.2.trans h4
    have hH0 : 0 ≤ ∑' k, H k := tsum_nonneg hHn
    have hG0 : 0 ≤ ∑' k, G k := tsum_nonneg hGn
    have hE13 : 0 < E1 * E3 := by positivity
    have hia0 : 0 ≤ 1 / Real.sqrt a := by positivity
    calc E1 * E3 * ((1 / y) * (1 / Real.sqrt a)) * ∑' k, H k + 2 * E1 * E3 * ∑' k, G k
        = E1 * E3 * ((1 / y) * (1 / Real.sqrt a) * ∑' k, H k) + 2 * E1 * E3 * ∑' k, G k := by ring
      _ ≤ E1 * E3 * ((1 / y) * (2 * y) * (16 * y / m)) + 2 * E1 * E3 * (8 * y / m) := by
          gcongr
      _ = (E1 * E3) * (48 * y / m) := by field_simp; ring
      _ ≤ _ := by
          have : 48 * y / m ≤ 50 / m * y := by
            calc 48 * y / m = 48 / m * y := by ring
              _ ≤ 50 / m * y := by gcongr; norm_num
          calc (E1 * E3) * (48 * y / m) ≤ (E1 * E3) * (50 / m * y) := by gcongr
            _ = _ := by ring

/-- The test function on an isotropic row (`P₂ = 0`). -/
lemma testFn_row_iso (ε : Bool) (z τ : ℍ) (P0 A m : ℝ) (k : ℤ) :
    testFn ε z τ ![P0, A + k * m, 0] =
      Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
          2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2) *
        (((if ε then (A + 2 * z.re * P0 + k * m) / z.im else 1) *
          Real.exp (-Real.pi * (τ.im / z.im ^ 2) * (A + 2 * z.re * P0 + k * m) ^ 2) : ℝ) : ℂ) := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  rw [testFn_apply]
  unfold TernaryThetaPartialDerivatives.scalarTerm TernaryThetaPartialDerivatives.uFactor
    TernaryThetaPartialDerivatives.vFactor
  rw [majorant_row, TernaryThetaOddSchwartz.negative_formula]
  simp only [TernaryTraceZero.quadratic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e : (((2 * Real.pi * (P0 ^ 2 + (A + k * m) * 0) : ℝ) : ℂ) * Complex.I) * (τ.re : ℂ) +
      ((-(2 * Real.pi) * ((P0 - z.re * 0) ^ 2 + (A + 2 * z.re * P0 - z.re ^ 2 * 0 + k * m) ^ 2 / (2 * z.im ^ 2) +
        z.im ^ 2 * 0 ^ 2 / 2) : ℝ) : ℂ) * (τ.im : ℂ) =
      (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 - 2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2) +
        ((-Real.pi * (τ.im / z.im ^ 2) * (A + 2 * z.re * P0 + k * m) ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add]
  cases ε
  · simp [Complex.ofReal_exp]
  · simp [Complex.ofReal_exp]
    ring_nf

lemma nrm_false (τ : ℍ) : nrm false τ = Real.sqrt τ.im := rfl

lemma nrm_true (τ : ℍ) : nrm true τ = τ.im * Real.sqrt τ.im := by
  show τ.im ^ (3 / 2 : ℝ) = _
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add τ.im_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

lemma norm_cis_row (τ : ℍ) (P0 : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
          2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2)‖ = Real.exp (-(2 * Real.pi * τ.im) * P0 ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, pow_two]

/-- **Poisson along an isotropic row.**  For a row with `P₂ = 0` the normalised row sum equals the main term
`(y/m)·e(uP₀²)e^{-2πvP₀²}` (even) resp. `0` (odd), up to `O(y² e^{-π y/m²})·e^{-2πvP₀²}`. -/
lemma iso_row_error {m : ℝ} (hm : 0 < m) (ε : Bool) (z τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im)
    (hvy : τ.im ≤ z.im) (hy : 1 ≤ z.im) (hmy : m ^ 2 ≤ z.im) (A P0 : ℝ) :
    ‖(nrm ε τ : ℂ) * ∑' k : ℤ, testFn ε z τ ![P0, A + k * m, 0] -
        (if ε then 0 else ((z.im / m : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
            2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2))‖ ≤
      (3 / m + 4 / m ^ 2) * z.im ^ 2 *
        (Real.exp (-(2 * Real.pi * τ.im) * P0 ^ 2) * Real.exp (-Real.pi * z.im / m ^ 2)) := by
  have hy0 : 0 < z.im := z.im_pos
  have hv0 : 1 / 4 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hv00 : 0 < τ.im := by linarith
  set y := z.im
  set v := τ.im
  set a := v / y ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have ham : a * m ^ 2 ≤ 1 := by
    rw [ha_def, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hsa : Real.sqrt a = Real.sqrt v / y := by
    rw [ha_def, Real.sqrt_div hv00.le, Real.sqrt_sq hy0.le]
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv00
  have hq : Real.exp (-Real.pi / (a * m ^ 2)) ≤ Real.exp (-Real.pi * y / m ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : Real.pi * y / m ^ 2 ≤ Real.pi / (a * m ^ 2) := by
      have e : Real.pi / (a * m ^ 2) = Real.pi * y ^ 2 / (v * m ^ 2) := by rw [ha_def]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hy0.le) (sq_nonneg m)) (sub_nonneg.2 hvy)]
    rw [neg_div, neg_mul, neg_div]
    linarith
  set E := Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
            2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2) with hE
  have hEn : ‖E‖ = Real.exp (-(2 * Real.pi * v) * P0 ^ 2) := norm_cis_row τ P0
  have hrow : ∀ k : ℤ, testFn ε z τ ![P0, A + k * m, 0] = E * (((if ε then (A + 2 * z.re * P0 + k * m) / y else 1) *
          Real.exp (-Real.pi * a * (A + 2 * z.re * P0 + k * m) ^ 2) : ℝ) : ℂ) := fun k => testFn_row_iso ε z τ P0 A m k
  simp_rw [hrow]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  set S := A + 2 * z.re * P0 with hS
  have hqn : 0 ≤ Real.exp (-Real.pi * y / m ^ 2) := (Real.exp_pos _).le
  have hq0 : 0 ≤ Real.exp (-Real.pi / (a * m ^ 2)) := (Real.exp_pos _).le
  cases ε
  · simp only [Bool.false_eq_true, if_false, one_mul, nrm_false]
    have hP := poisson_even ha hm ham S
    set T := ∑' k : ℤ, Real.exp (-Real.pi * a * (S + k * m) ^ 2) with hT
    have e1 : ((Real.sqrt v : ℝ) : ℂ) * (E * ((T : ℝ) : ℂ)) -
        ((y / m : ℝ) : ℂ) * E = E * ((Real.sqrt v  * T - y / m : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, norm_mul, hEn, Complex.norm_real, Real.norm_eq_abs]
    have e2 : Real.sqrt v  * T - y / m =
        Real.sqrt v * (T - 1 / (m * Real.sqrt a)) := by
      rw [hsa]; field_simp
    rw [e2, abs_mul, abs_of_pos hsv]
    have e3 : Real.sqrt v * (3 / (m * Real.sqrt a)) = 3 * y / m := by rw [hsa]; field_simp
    calc Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (Real.sqrt v * |T - 1 / (m * Real.sqrt a)|)
        ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (Real.sqrt v * (3 / (m * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)))) := by
          gcongr
      _ = Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (3 * y / m * Real.exp (-Real.pi / (a * m ^ 2))) := by
          rw [← e3]; ring
      _ ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (3 * y / m * Real.exp (-Real.pi * y / m ^ 2)) := by gcongr
      _ ≤ _ := by
          have : 3 * y / m ≤ (3 / m + 4 / m ^ 2) * y ^ 2 := by
            have h1 : 3 * y / m ≤ 3 / m * y ^ 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]; nlinarith
            have h2 : 0 ≤ 4 / m ^ 2 * y ^ 2 := by positivity
            nlinarith
          calc _ ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * ((3 / m + 4 / m ^ 2) * y ^ 2 * Real.exp (-Real.pi * y / m ^ 2)) := by
                gcongr
            _ = _ := by ring
  · simp only [if_true, sub_zero, nrm_true]
    have hP := poisson_odd ha hm ham S
    have e1 : ∑' k : ℤ, ((S + k * m) / y * Real.exp (-Real.pi * a * (S + k * m) ^ 2)) =
        (1 / y) * ∑' k : ℤ, (S + k * m) * Real.exp (-Real.pi * a * (S + k * m) ^ 2) := by
      rw [← tsum_mul_left]
      congr 1; funext k; ring
    rw [e1]
    set T := ∑' k : ℤ, (S + k * m) * Real.exp (-Real.pi * a * (S + k * m) ^ 2) with hT
    have e2 : ((v * Real.sqrt v : ℝ) : ℂ) * (E * (((1 / y) * T : ℝ) : ℂ)) =
        E * ((v * Real.sqrt v * ((1 / y) * T) : ℝ) : ℂ) := by push_cast; ring
    rw [e2, norm_mul, hEn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < v * Real.sqrt v),
      abs_mul, abs_of_pos (by positivity : 0 < 1 / y)]
    have key : v * Real.sqrt v * (1 / y) * (4 / (m ^ 2 * a * Real.sqrt a)) = 4 * y ^ 2 / m ^ 2 := by
      rw [ha_def, hsa]; field_simp
    have hT' : |T| ≤ 4 / (m ^ 2 * a * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)) := hP
    calc Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (v * Real.sqrt v * (1 / y * |T|))
        = Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (v * Real.sqrt v * (1 / y) * |T|) := by ring
      _ ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) *
            (v * Real.sqrt v * (1 / y) * (4 / (m ^ 2 * a * Real.sqrt a) * Real.exp (-Real.pi / (a * m ^ 2)))) := by
          gcongr
      _ = Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (4 * y ^ 2 / m ^ 2 * Real.exp (-Real.pi / (a * m ^ 2))) := by
          rw [← key]; ring
      _ ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * (4 * y ^ 2 / m ^ 2 * Real.exp (-Real.pi * y / m ^ 2)) := by gcongr
      _ ≤ _ := by
          have : 4 * y ^ 2 / m ^ 2 ≤ (3 / m + 4 / m ^ 2) * y ^ 2 := by
            have h2 : 0 ≤ 3 / m * y ^ 2 := by positivity
            nlinarith [show 4 * y ^ 2 / m ^ 2 = 4 / m ^ 2 * y ^ 2 by ring]
          calc _ ≤ Real.exp (-(2 * Real.pi * v) * P0 ^ 2) * ((3 / m + 4 / m ^ 2) * y ^ 2 * Real.exp (-Real.pi * y / m ^ 2)) := by
                gcongr
            _ = _ := by ring

end DirichletWeylBound.POS.CuspSplit
