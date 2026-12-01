module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitRows

set_option maxSynthPendingDepth 3

/-!
# Assembly of the near-cusp estimate over an abstract family of rows

`near_abstract`: for rows `r ∈ ℤ²` with data `(P₀ r, A r, P₂ r)` satisfying the separation and discreteness
hypotheses, the normalised sum over `(r, n₂)` of the test function equals `y · Kmain` up to `O(e^{-c y})`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane Complex

/-- The Poisson main term of a single row (zero unless the row is isotropic and the parity is even). -/
def mainRow (ε : Bool) (z τ : ℍ) (m P0 P2 : ℝ) : ℂ :=
  if ε then 0 else if P2 = 0 then ((z.im / m : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
      2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2) else 0

/-- The decay profile over the rows. -/
def rowW (x y P0 P2 : ℝ) : ℝ :=
  Real.exp (-(Real.pi * Real.sqrt 3) * (P0 - x * P2) ^ 2) *
    Real.exp (-(Real.pi * Real.sqrt 3 / 8 * y ^ 2) * P2 ^ 2)

/-- The error constant of a row. -/
def rowC (ε : Bool) (z τ : ℍ) (m δ : ℝ) : ℝ :=
  (3 / m + 4 / m ^ 2) * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) +
    nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2)

lemma rowC_nonneg (ε : Bool) (z τ : ℍ) {m δ : ℝ} (hm : 0 < m) : 0 ≤ rowC ε z τ m δ := by
  unfold rowC
  have : 0 ≤ nrm ε τ := by
    cases ε
    · exact Real.sqrt_nonneg _
    · exact Real.rpow_nonneg τ.im_pos.le _
  have := z.im_pos
  positivity

lemma sqrt3_ge_one : (1 : ℝ) ≤ Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

/-- **Row error bound.** -/
lemma row_err_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (ε : Bool) (z τ : ℍ)
    (hv : Real.sqrt 3 / 2 ≤ τ.im) (hvy : τ.im ≤ z.im) (hy : 1 ≤ z.im) (hmy : m ^ 2 ≤ z.im)
    (A P0 P2 : ℝ) (hdisc : P2 = 0 ∨ δ ≤ |P2|) :
    ‖(nrm ε τ : ℂ) * ∑' k : ℤ, testFn ε z τ ![P0, A + k * m, P2] - mainRow ε z τ m P0 P2‖ ≤
      rowC ε z τ m δ * rowW z.re z.im P0 P2 := by
  have hW : 0 < rowW z.re z.im P0 P2 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hC1 : 0 ≤ (3 / m + 4 / m ^ 2) * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) := by
    have := z.im_pos; positivity
  have hnrm : 0 ≤ nrm ε τ := by
    cases ε
    · exact Real.sqrt_nonneg _
    · exact Real.rpow_nonneg τ.im_pos.le _
  have hs3 := sqrt3_ge_one
  rcases hdisc with h0 | hd
  · subst h0
    have h := iso_row_error hm ε z τ hv hvy hy hmy A P0
    have hmr : mainRow ε z τ m P0 0 = (if ε then 0 else ((z.im / m : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * (P0 : ℂ) ^ 2 -
            2 * Real.pi * (τ.im : ℂ) * (P0 : ℂ) ^ 2)) := by
      cases ε <;> simp [mainRow]
    rw [hmr]
    refine h.trans ?_
    have hE : Real.exp (-(2 * Real.pi * τ.im) * P0 ^ 2) ≤ rowW z.re z.im P0 0 := by
      unfold rowW
      have : Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * (0 : ℝ) ^ 2) = 1 := by simp
      rw [this, mul_one, mul_zero, sub_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg P0, Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg P0)]
    have hC : (3 / m + 4 / m ^ 2) * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) ≤ rowC ε z τ m δ := by
      unfold rowC
      have : 0 ≤ nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2) := by
        have := z.im_pos; positivity
      linarith
    calc (3 / m + 4 / m ^ 2) * z.im ^ 2 * (Real.exp (-(2 * Real.pi * τ.im) * P0 ^ 2) * Real.exp (-Real.pi * z.im / m ^ 2))
        = (3 / m + 4 / m ^ 2) * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) * Real.exp (-(2 * Real.pi * τ.im) * P0 ^ 2) := by ring
      _ ≤ rowC ε z τ m δ * rowW z.re z.im P0 0 :=
          mul_le_mul hC hE (Real.exp_pos _).le (rowC_nonneg ε z τ hm)
  · have hP2 : P2 ≠ 0 := by
      intro h; rw [h] at hd; simp at hd; linarith
    have hmr : mainRow ε z τ m P0 P2 = 0 := by cases ε <;> simp [mainRow, hP2]
    rw [hmr, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnrm]
    obtain ⟨hs, hb⟩ := row_bound hm ε z τ hv hvy hy hmy A P0 P2
    have hn := norm_tsum_le_tsum_norm hs
    have hy0 := z.im_pos
    have hv0 : 0 < τ.im := by linarith
    -- exponent comparisons
    have hE1 : Real.exp (-(2 * Real.pi * τ.im) * (P0 - z.re * P2) ^ 2) ≤
        Real.exp (-(Real.pi * Real.sqrt 3) * (P0 - z.re * P2) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (P0 - z.re * P2), Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg (P0 - z.re * P2))]
    have hP2sq : δ ^ 2 ≤ P2 ^ 2 := by
      rw [← sq_abs P2]; exact pow_le_pow_left₀ hδ.le hd 2
    have hE3 : Real.exp (-(Real.pi * τ.im * z.im ^ 2 / 2) * P2 ^ 2) ≤
        Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2) *
          Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * P2 ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ Real.pi * z.im ^ 2 := by positivity
      have h2 : Real.sqrt 3 / 4 ≤ τ.im / 2 := by linarith
      nlinarith [mul_nonneg h1 (sq_nonneg P2), mul_nonneg h1 (sub_nonneg.2 hP2sq),
        mul_nonneg (mul_nonneg h1 (sq_nonneg P2)) (sub_nonneg.2 h2)]
    calc nrm ε τ * ‖∑' k : ℤ, testFn ε z τ ![P0, A + k * m, P2]‖
        ≤ nrm ε τ * ∑' k : ℤ, ‖testFn ε z τ ![P0, A + k * m, P2]‖ := mul_le_mul_of_nonneg_left hn hnrm
      _ ≤ nrm ε τ * ((50 / m) * z.im * (Real.exp (-(2 * Real.pi * τ.im) * (P0 - z.re * P2) ^ 2) *
          Real.exp (-(Real.pi * τ.im * z.im ^ 2 / 2) * P2 ^ 2))) := mul_le_mul_of_nonneg_left hb hnrm
      _ ≤ nrm ε τ * ((50 / m) * z.im * (Real.exp (-(Real.pi * Real.sqrt 3) * (P0 - z.re * P2) ^ 2) *
          (Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2) *
          Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * P2 ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hE1 hE3 (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)) hnrm
      _ = (nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2)) *
            rowW z.re z.im P0 P2 := by
          unfold rowW
          ring
      _ ≤ _ := by
          unfold rowC
          have : 0 ≤ (3 / m + 4 / m ^ 2) * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) := hC1
          gcongr
          linarith

/-- The universal constant bounding `Σ_r rowW`. -/
def Ksep (e : ℝ) : ℝ :=
  (Real.exp (Real.pi * Real.sqrt 3 * e ^ 2) *
      ∑' j : ℤ, Real.exp (-(Real.pi * Real.sqrt 3 * e ^ 2 / 2) * (j : ℝ) ^ 2)) *
    (Real.exp (Real.pi * Real.sqrt 3 / 8) *
      ∑' l : ℤ, Real.exp (-(Real.pi * Real.sqrt 3 / 8 / 2) * (l : ℝ) ^ 2))

lemma rowW_sum {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (P0 P2 : ℤ × ℤ → ℝ)
    (hsep : ∀ r r', r ≠ r' → δ ≤ |P2 r - P2 r'| ∨ (P2 r = P2 r' ∧ e ≤ |P0 r - P0 r'|))
    (x y : ℝ) (hy : 1 ≤ y) (hyδ : 1 / δ ≤ y) :
    Summable (fun r => rowW x y (P0 r) (P2 r)) ∧ ∑' r, rowW x y (P0 r) (P2 r) ≤ Ksep e := by
  have hy0 : 0 < y := by linarith
  have hs3 := sqrt3_ge_one
  have hd : 1 / y ≤ δ := by
    rw [div_le_iff₀ hy0]
    rw [div_le_iff₀ hδ] at hyδ
    linarith
  have hb : 0 < Real.pi * Real.sqrt 3 / 8 * y ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := tsum_sep_gauss (fun r => P0 r - x * P2 r) P2 (a := Real.pi * Real.sqrt 3)
    (b := Real.pi * Real.sqrt 3 / 8 * y ^ 2) (e := e) (d := 1 / y) (by positivity) hb he
    (by positivity) (by
      intro r r' hr
      rcases hsep r r' hr with h | ⟨h, h'⟩
      · left; exact hd.trans h
      · right
        refine ⟨h, ?_⟩
        have : P0 r - x * P2 r - (P0 r' - x * P2 r') = P0 r - P0 r' := by rw [h]; ring
        simpa only [this] using h')
  have hbd : Real.pi * Real.sqrt 3 / 8 * y ^ 2 * (1 / y) ^ 2 = Real.pi * Real.sqrt 3 / 8 := by
    field_simp
  rw [hbd] at h2
  have hfun : (fun r => rowW x y (P0 r) (P2 r)) =
      fun r => Real.exp (-(Real.pi * Real.sqrt 3) * (P0 r - x * P2 r) ^ 2 -
        (Real.pi * Real.sqrt 3 / 8 * y ^ 2) * P2 r ^ 2) := by
    funext r
    unfold rowW
    rw [← Real.exp_add]; congr 1; ring
  rw [hfun]
  exact ⟨h1, h2⟩

/-- The (coefficient of the) Poisson main term over all rows. -/
def mainK (ε : Bool) (τ : ℍ) (m : ℝ) (P0 P2 : ℤ × ℤ → ℝ) : ℂ :=
  match ε with
  | false => ((1 / m : ℝ) : ℂ) * ∑' r : ℤ × ℤ, (if P2 r = 0 then
      Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * ((P0 r : ℝ) : ℂ) ^ 2 -
        2 * Real.pi * (τ.im : ℂ) * ((P0 r : ℝ) : ℂ) ^ 2) else 0)
  | true => 0

lemma nrm_nonneg_aux (ε : Bool) (τ : ℍ) : 0 ≤ nrm ε τ := by
  cases ε
  · exact Real.sqrt_nonneg _
  · exact Real.rpow_nonneg τ.im_pos.le _

lemma near_core {m e δ : ℝ} (hm : 0 < m) (he : 0 < e) (hδ : 0 < δ) (P0 P2 A : ℤ × ℤ → ℝ)
    (hsep : ∀ r r', r ≠ r' → δ ≤ |P2 r - P2 r'| ∨ (P2 r = P2 r' ∧ e ≤ |P0 r - P0 r'|))
    (hdisc : ∀ r, P2 r = 0 ∨ δ ≤ |P2 r|) (ε : Bool) (z τ : ℍ)
    (hv : Real.sqrt 3 / 2 ≤ τ.im) (hvy : τ.im ≤ z.im) (hy : 1 ≤ z.im) (hmy : m ^ 2 ≤ z.im)
    (hyδ : 1 / δ ≤ z.im) :
    ‖(nrm ε τ : ℂ) * ∑' p : (ℤ × ℤ) × ℤ, testFn ε z τ ![P0 p.1, A p.1 + (p.2 : ℝ) * m, P2 p.1] -
        (z.im : ℂ) * mainK ε τ m P0 P2‖ ≤ rowC ε z τ m δ * Ksep e := by
  have hy0 := z.im_pos
  have hs3 := sqrt3_ge_one
  have hv00 : 0 < τ.im := by linarith
  obtain ⟨hWs, hWb⟩ := rowW_sum he hδ P0 P2 hsep z.re z.im hy hyδ
  set W : ℤ × ℤ → ℝ := fun r => rowW z.re z.im (P0 r) (P2 r) with hW
  have hWp : ∀ r, 0 < W r := fun r => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  set F : (ℤ × ℤ) × ℤ → ℂ := fun p => testFn ε z τ ![P0 p.1, A p.1 + (p.2 : ℝ) * m, P2 p.1] with hF
  set R : ℤ × ℤ → ℂ := fun r => ∑' k : ℤ, testFn ε z τ ![P0 r, A r + (k : ℝ) * m, P2 r] with hR
  -- row bounds
  have hrow : ∀ r, Summable (fun k : ℤ => ‖F (r, k)‖) ∧ ∑' k : ℤ, ‖F (r, k)‖ ≤ (50 / m * z.im) * W r := by
    intro r
    obtain ⟨hs, hb⟩ := row_bound hm ε z τ hv hvy hy hmy (A r) (P0 r) (P2 r)
    refine ⟨hs, hb.trans ?_⟩
    have hE1 : Real.exp (-(2 * Real.pi * τ.im) * (P0 r - z.re * P2 r) ^ 2) ≤
        Real.exp (-(Real.pi * Real.sqrt 3) * (P0 r - z.re * P2 r) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg (P0 r - z.re * P2 r))]
    have hE3 : Real.exp (-(Real.pi * τ.im * z.im ^ 2 / 2) * P2 r ^ 2) ≤
        Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * P2 r ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ Real.pi * z.im ^ 2 * P2 r ^ 2 := by positivity
      nlinarith [mul_nonneg h1 (sub_nonneg.2 (show Real.sqrt 3 / 4 ≤ τ.im / 2 by linarith))]
    calc 50 / m * z.im * (Real.exp (-(2 * Real.pi * τ.im) * (P0 r - z.re * P2 r) ^ 2) *
          Real.exp (-(Real.pi * τ.im * z.im ^ 2 / 2) * P2 r ^ 2))
        ≤ 50 / m * z.im * (Real.exp (-(Real.pi * Real.sqrt 3) * (P0 r - z.re * P2 r) ^ 2) *
          Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * P2 r ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE1 hE3 (Real.exp_pos _).le (Real.exp_pos _).le)
            (by positivity)
      _ = _ := rfl
  have hRb : ∀ r, ‖R r‖ ≤ (50 / m * z.im) * W r := fun r =>
    (norm_tsum_le_tsum_norm (hrow r).1).trans (hrow r).2
  -- summability of the norms over the product
  have hsumN : Summable (fun p : (ℤ × ℤ) × ℤ => ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun r => (hrow r).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun r => tsum_nonneg fun _ => norm_nonneg _)
      (fun r => (hrow r).2) (hWs.mul_left _)
  have hsumF : Summable F := hsumN.of_norm
  have htp : ∑' p, F p = ∑' r, R r := hsumF.tsum_prod
  have hnR : Summable (fun r => (nrm ε τ : ℂ) * R r) := by
    refine Summable.of_norm_bounded (g := fun r => nrm ε τ * ((50 / m * z.im) * W r)) ((hWs.mul_left _).mul_left _) ?_
    intro r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nrm_nonneg_aux ε τ)]
    exact mul_le_mul_of_nonneg_left (hRb r) (nrm_nonneg_aux ε τ)
  have hzm : 0 ≤ z.im / m := by positivity
  have hmain : ∀ r, ‖mainRow ε z τ m (P0 r) (P2 r)‖ ≤ (z.im / m) * W r := by
    intro r
    by_cases h0 : P2 r = 0
    · cases ε
      · simp only [mainRow, h0, Bool.false_eq_true, if_false, if_true, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        rw [norm_cis_row, abs_of_nonneg hzm]
        apply mul_le_mul_of_nonneg_left _ hzm
        have : W r = Real.exp (-(Real.pi * Real.sqrt 3) * (P0 r) ^ 2) := by
          simp [hW, rowW, h0]
        rw [this]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg (P0 r))]
      · simp only [mainRow, if_true, norm_zero]; exact mul_nonneg hzm (hWp r).le
    · cases ε
      · simp only [mainRow, h0, Bool.false_eq_true, if_false, norm_zero]; exact mul_nonneg hzm (hWp r).le
      · simp only [mainRow, if_true, norm_zero]; exact mul_nonneg hzm (hWp r).le
  have hsm : Summable (fun r => mainRow ε z τ m (P0 r) (P2 r)) :=
    Summable.of_norm_bounded (g := fun r => (z.im / m) * W r) (hWs.mul_left _) hmain
  have hmk : (z.im : ℂ) * mainK ε τ m P0 P2 = ∑' r, mainRow ε z τ m (P0 r) (P2 r) := by
    cases ε
    · simp only [mainK, mainRow, Bool.false_eq_true, if_false]
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext r
      split_ifs <;> push_cast <;> ring
    · simp [mainK, mainRow]
  rw [htp, hmk, ← tsum_mul_left, ← Summable.tsum_sub hnR hsm]
  have hd : ∀ r, ‖(nrm ε τ : ℂ) * R r - mainRow ε z τ m (P0 r) (P2 r)‖ ≤ rowC ε z τ m δ * W r := fun r =>
    row_err_le hm hδ ε z τ hv hvy hy hmy (A r) (P0 r) (P2 r) (hdisc r)
  have hsd : Summable (fun r => ‖(nrm ε τ : ℂ) * R r - mainRow ε z τ m (P0 r) (P2 r)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd (hWs.mul_left _)
  calc ‖∑' r, ((nrm ε τ : ℂ) * R r - mainRow ε z τ m (P0 r) (P2 r))‖
      ≤ ∑' r, ‖(nrm ε τ : ℂ) * R r - mainRow ε z τ m (P0 r) (P2 r)‖ := norm_tsum_le_tsum_norm hsd
    _ ≤ ∑' r, rowC ε z τ m δ * W r := hsd.tsum_le_tsum hd (hWs.mul_left _)
    _ = rowC ε z τ m δ * ∑' r, W r := tsum_mul_left
    _ ≤ rowC ε z τ m δ * Ksep e := mul_le_mul_of_nonneg_left hWb (rowC_nonneg ε z τ hm)

lemma poly_exp_absorb (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → y ^ k * Real.exp (-κ * y) ≤ C * Real.exp (-(κ / 2) * y) := by
  refine ⟨(k.factorial : ℝ) * (2 / κ) ^ k, by positivity, fun y hy => ?_⟩
  have h := Real.pow_div_factorial_le_exp (κ * y / 2) (by positivity) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : y ^ k ≤ (k.factorial : ℝ) * (2 / κ) ^ k * Real.exp (κ * y / 2) := by
    have : (κ * y / 2) ^ k ≤ k.factorial * Real.exp (κ * y / 2) := by
      have := (div_le_iff₀ hk).mp h
      linarith
    have e : y ^ k = (2 / κ) ^ k * (κ * y / 2) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    calc (2 / κ) ^ k * (κ * y / 2) ^ k ≤ (2 / κ) ^ k * (k.factorial * Real.exp (κ * y / 2)) := by gcongr
      _ = _ := by ring
  calc y ^ k * Real.exp (-κ * y) ≤ (k.factorial : ℝ) * (2 / κ) ^ k * Real.exp (κ * y / 2) * Real.exp (-κ * y) := by
        gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma nrm_le_eight (ε : Bool) (τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im) : nrm ε τ ≤ 8 * τ.im ^ 2 := by
  have hs3 := sqrt3_ge_one
  have hv0 : 1 / 4 ≤ τ.im := by linarith
  have hq : 1 / 2 ≤ Real.sqrt τ.im := Real.le_sqrt_of_sq_le (by nlinarith)
  have hq2 : Real.sqrt τ.im ^ 2 = τ.im := Real.sq_sqrt (by linarith)
  cases ε
  · rw [nrm_false]
    nlinarith [sq_nonneg (Real.sqrt τ.im), mul_pos (by linarith : (0:ℝ) < Real.sqrt τ.im) (by linarith : (0:ℝ) < Real.sqrt τ.im)]
  · rw [nrm_true]
    nlinarith [sq_nonneg (Real.sqrt τ.im)]

theorem near_abstract {m e δ : ℝ} (hm : 0 < m) (he : 0 < e) (hδ : 0 < δ) (P0 P2 A : ℤ × ℤ → ℝ)
    (hsep : ∀ r r', r ≠ r' → δ ≤ |P2 r - P2 r'| ∨ (P2 r = P2 r' ∧ e ≤ |P0 r - P0 r'|))
    (hdisc : ∀ r, P2 r = 0 ∨ δ ≤ |P2 r|) (ε : Bool) :
    ∃ C c Y : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z τ : ℍ, Y ≤ z.im → Real.sqrt 3 / 2 ≤ τ.im → τ.im ≤ z.im →
      ‖(nrm ε τ : ℂ) * ∑' p : (ℤ × ℤ) × ℤ, testFn ε z τ ![P0 p.1, A p.1 + (p.2 : ℝ) * m, P2 p.1] -
        (z.im : ℂ) * mainK ε τ m P0 P2‖ ≤ C * τ.im ^ 2 * Real.exp (-c * z.im) := by
  have hs3 := sqrt3_ge_one
  set κ1 := Real.pi / m ^ 2 with hκ1
  set κ2 := Real.pi * Real.sqrt 3 / 8 * δ ^ 2 with hκ2
  have hκ1p : 0 < κ1 := by positivity
  have hκ2p : 0 < κ2 := by positivity
  obtain ⟨C1, hC1, h1⟩ := poly_exp_absorb 2 hκ1p
  obtain ⟨C2, hC2, h2⟩ := poly_exp_absorb 1 hκ2p
  set c := min (κ1 / 2) (κ2 / 2) with hc
  have hcp : 0 < c := lt_min (by positivity) (by positivity)
  have hK : 0 ≤ Ksep e := by
    unfold Ksep
    have : ∀ (c : ℝ), 0 ≤ ∑' j : ℤ, Real.exp (-c * (j : ℝ) ^ 2) := fun c => tsum_nonneg fun _ => (Real.exp_pos _).le
    have a1 := this (Real.pi * Real.sqrt 3 * e ^ 2 / 2)
    have a2 := this (Real.pi * Real.sqrt 3 / 8 / 2)
    positivity
  set c3 := 3 / m + 4 / m ^ 2 with hc3
  have hc3p : 0 ≤ c3 := by positivity
  refine ⟨Ksep e * (16 * c3 * C1 + 400 / m * C2), c, max (max 1 (m ^ 2)) (1 / δ), by positivity, hcp, ?_⟩
  intro z τ hY hv hvy
  have hy1 : 1 ≤ z.im := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hY
  have hmy : m ^ 2 ≤ z.im := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hyδ : 1 / δ ≤ z.im := (le_max_right _ _).trans hY
  have hcore := near_core hm he hδ P0 P2 A hsep hdisc ε z τ hv hvy hy1 hmy hyδ
  refine hcore.trans ?_
  have hy0 : 0 < z.im := z.im_pos
  have hv14 : 1 / 4 ≤ τ.im := by linarith
  have hv2 : 1 ≤ 16 * τ.im ^ 2 := by nlinarith
  have hec : ∀ κ : ℝ, κ / 2 ≥ c → ∀ y : ℝ, 0 ≤ y → Real.exp (-(κ / 2) * y) ≤ Real.exp (-c * y) := by
    intro κ hκ y hy
    apply Real.exp_le_exp.mpr
    nlinarith
  -- first term
  have hT1 : c3 * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) ≤ c3 * C1 * 16 * τ.im ^ 2 * Real.exp (-c * z.im) := by
    have e1 : Real.exp (-Real.pi * z.im / m ^ 2) = Real.exp (-κ1 * z.im) := by
      congr 1; rw [hκ1]; ring
    have := h1 z.im hy0.le
    rw [e1]
    calc c3 * z.im ^ 2 * Real.exp (-κ1 * z.im) ≤ c3 * (C1 * Real.exp (-(κ1 / 2) * z.im)) := by
          rw [mul_assoc]; gcongr
      _ ≤ c3 * (C1 * Real.exp (-c * z.im)) := by
          gcongr
          exact min_le_left _ _
      _ ≤ c3 * (C1 * (16 * τ.im ^ 2 * Real.exp (-c * z.im))) := by
          gcongr
          nlinarith [Real.exp_pos (-c * z.im)]
      _ = _ := by ring
  have hT2 : nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2) ≤
      400 / m * C2 * τ.im ^ 2 * Real.exp (-c * z.im) := by
    have e1 : Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2) ≤ Real.exp (-κ2 * z.im) := by
      apply Real.exp_le_exp.mpr
      rw [hκ2]
      have : 0 ≤ Real.pi * Real.sqrt 3 / 8 * δ ^ 2 := by positivity
      nlinarith [mul_nonneg this (mul_nonneg hy0.le (sub_nonneg.2 hy1))]
    have h2' := h2 z.im hy0.le
    rw [pow_one] at h2'
    have hn := nrm_le_eight ε τ hv
    have hn0 := nrm_nonneg_aux ε τ
    calc nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2)
        ≤ (8 * τ.im ^ 2) * (50 / m) * z.im * Real.exp (-κ2 * z.im) := by
          gcongr
      _ = (8 * τ.im ^ 2) * (50 / m) * (z.im * Real.exp (-κ2 * z.im)) := by ring
      _ ≤ (8 * τ.im ^ 2) * (50 / m) * (C2 * Real.exp (-(κ2 / 2) * z.im)) := by gcongr
      _ ≤ (8 * τ.im ^ 2) * (50 / m) * (C2 * Real.exp (-c * z.im)) := by
          gcongr
          exact min_le_right _ _
      _ = _ := by ring
  unfold rowC
  calc (c3 * z.im ^ 2 * Real.exp (-Real.pi * z.im / m ^ 2) +
        nrm ε τ * (50 / m) * z.im * Real.exp (-(Real.pi * Real.sqrt 3 / 8 * z.im ^ 2) * δ ^ 2)) * Ksep e
      ≤ (c3 * C1 * 16 * τ.im ^ 2 * Real.exp (-c * z.im) + 400 / m * C2 * τ.im ^ 2 * Real.exp (-c * z.im)) * Ksep e := by
        gcongr
    _ = _ := by ring

end DirichletWeylBound.POS.CuspSplit
