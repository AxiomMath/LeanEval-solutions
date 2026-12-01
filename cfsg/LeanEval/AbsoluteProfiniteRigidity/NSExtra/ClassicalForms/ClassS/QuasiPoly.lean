module

public import Mathlib

/-!
# Quasi-polynomial bounds

`qpoly c n Q = exp (c · √(n+1)) · (log₂ Q + 1) ^ (c · log₂ (n+1) + c)`: the quasi-polynomial
shape of the class-count bound for maximal subgroups of classical groups
(`n` = rank, `Q` = field order).  Polynomial bounds are absorbed
(`pow_mul_pow_le_qpoly`), and `qpoly c r Q ^ 2 ≤ C · Q ^ (r / 4)` (`qpoly_sq_le`).
-/

@[expose] public section

namespace RandomGeneration

/-- The quasi-polynomial `exp (c √(n+1)) · (log₂ Q + 1) ^ (c log₂ (n+1) + c)`. -/
noncomputable def qpoly (c n Q : ℝ) : ℝ :=
  Real.exp (c * Real.sqrt (n + 1)) * (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c)

lemma logb_two_nonneg_of_one_le {Q : ℝ} (hQ : 1 ≤ Q) : 0 ≤ Real.logb 2 Q :=
  Real.logb_nonneg one_lt_two hQ

lemma qpoly_nonneg {c n Q : ℝ} (hQ : 1 ≤ Q) : 0 ≤ qpoly c n Q := by
  have := logb_two_nonneg_of_one_le hQ
  unfold qpoly
  positivity

/-- `qpoly` is monotone in `n` and `Q`. -/
lemma qpoly_mono {c n n' Q Q' : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hnn : n ≤ n') (hQ : 1 ≤ Q)
    (hQQ : Q ≤ Q') : qpoly c n Q ≤ qpoly c n' Q' := by
  have hQ' : 1 ≤ Q' := hQ.trans hQQ
  have h1 : Real.sqrt (n + 1) ≤ Real.sqrt (n' + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.logb 2 (n + 1) ≤ Real.logb 2 (n' + 1) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have h3 : Real.logb 2 Q ≤ Real.logb 2 Q' :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hQQ
  have h3' := logb_two_nonneg_of_one_le hQ
  unfold qpoly
  apply mul_le_mul
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hc)
  · calc (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c)
        ≤ (Real.logb 2 Q' + 1) ^ (c * Real.logb 2 (n + 1) + c) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by nlinarith)
  · have : 0 ≤ Real.logb 2 Q + 1 := by linarith
    positivity
  · positivity

lemma qpoly_add_self (c n Q : ℝ) : qpoly c n Q + qpoly c n Q = 2 * qpoly c n Q := by ring

/-- `qpoly` is monotone in the constant `c` (for `Q ≥ 1`, `n ≥ 0`). -/
lemma qpoly_mono_c' {c c' n Q : ℝ} (hc : c ≤ c') (hn : 0 ≤ n) (hQ : 1 ≤ Q) :
    qpoly c n Q ≤ qpoly c' n Q := by
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hs := Real.sqrt_nonneg (n + 1)
  unfold qpoly
  apply mul_le_mul
  · exact Real.exp_le_exp.2 (by nlinarith)
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  · have : 0 ≤ Real.logb 2 Q + 1 := by linarith
    positivity
  · positivity

/-- A real power of `x` is absorbed by `exp (c √x)`, up to a constant. -/
lemma rpow_le_exp_sqrt {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c) :
    ∃ D : ℝ, ∀ x : ℝ, 0 < x → x ^ k ≤ Real.exp D * Real.exp (c * Real.sqrt x) := by
  set ε : ℝ := c / (2 * (k + 1)) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * k * (-1 - Real.log ε), fun x hx => ?_⟩
  set s := Real.sqrt x with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hss : s * s = x := Real.mul_self_sqrt hx.le
  have hl : Real.log s ≤ ε * s - 1 - Real.log ε := by
    have := Real.log_le_sub_one_of_pos (x := ε * s) (by positivity)
    rw [Real.log_mul hε0.ne' hs0.ne'] at this
    linarith
  have hlx : Real.log x = 2 * Real.log s := by
    rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
  have h2kε : 2 * k * ε ≤ c := by
    have e : 2 * k * ε = c * (k / (k + 1)) := by rw [hε]; field_simp
    have : k / (k + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [e]; nlinarith
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [mul_comm, hlx]
  nlinarith [mul_le_mul_of_nonneg_left hl hk, mul_le_mul_of_nonneg_right h2kε hs0.le]

/-- Polynomial bounds are absorbed: `(n+1)^a (log₂ Q + 1)^b ≤ C · qpoly c n Q` when `b ≤ c`. -/
lemma pow_mul_pow_le_qpoly {c : ℝ} (hc : 0 < c) (a b : ℕ) (hb : (b : ℝ) ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Q : ℝ, 0 ≤ n → 1 ≤ Q →
      (n + 1) ^ a * (Real.logb 2 Q + 1) ^ b ≤ C * qpoly c n Q := by
  obtain ⟨D, hD⟩ := rpow_le_exp_sqrt (k := (a : ℝ)) (c := c) (Nat.cast_nonneg _) hc
  refine ⟨Real.exp D, Real.exp_pos _, fun n Q hn hQ => ?_⟩
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  unfold qpoly
  have e1 := hD (n + 1) (by linarith)
  rw [Real.rpow_natCast] at e1
  have e2 : (Real.logb 2 Q + 1) ^ b ≤ (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have : 0 ≤ (Real.logb 2 Q + 1) ^ b := by positivity
  calc (n + 1) ^ a * (Real.logb 2 Q + 1) ^ b
      ≤ (Real.exp D * Real.exp (c * Real.sqrt (n + 1))) *
        (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) :=
        mul_le_mul e1 e2 this (by positivity)
    _ = _ := by ring

/-- `qpoly c n Q * (n+1)^a ≤ C · qpoly c' n Q` for `c < c'`. -/
lemma qpoly_mul_pow_le {c c' : ℝ} (hc : 0 ≤ c) (hcc : c < c') (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Q : ℝ, 0 ≤ n → 1 ≤ Q →
      qpoly c n Q * (n + 1) ^ a ≤ C * qpoly c' n Q := by
  obtain ⟨D, hD⟩ := rpow_le_exp_sqrt (k := (a : ℝ)) (c := c' - c) (Nat.cast_nonneg _)
    (sub_pos.2 hcc)
  refine ⟨Real.exp D, Real.exp_pos _, fun n Q hn hQ => ?_⟩
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have e1 := hD (n + 1) (by linarith)
  rw [Real.rpow_natCast] at e1
  have e2 : (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) ≤
      (Real.logb 2 Q + 1) ^ (c' * Real.logb 2 (n + 1) + c') :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have e3 : 0 ≤ (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) := by positivity
  have e4 : Real.exp (c * Real.sqrt (n + 1)) * Real.exp ((c' - c) * Real.sqrt (n + 1))
      = Real.exp (c' * Real.sqrt (n + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold qpoly
  calc Real.exp (c * Real.sqrt (n + 1)) *
        (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) * (n + 1) ^ a
      = (Real.exp (c * Real.sqrt (n + 1)) * (n + 1) ^ a) *
        (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) := by ring
    _ ≤ (Real.exp (c * Real.sqrt (n + 1)) *
          (Real.exp D * Real.exp ((c' - c) * Real.sqrt (n + 1)))) *
        (Real.logb 2 Q + 1) ^ (c' * Real.logb 2 (n + 1) + c') := by
        apply mul_le_mul _ e2 e3 (by positivity)
        exact mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = _ := by rw [← e4]; ring

/-- `log (r+1) ≤ ε r + (ε - 1 - log ε)`. -/
lemma log_add_one_le_aux {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (r + 1) ≤ ε * r + (ε - 1 - Real.log ε) := by
  have h := Real.log_le_sub_one_of_pos (x := ε * (r + 1)) (by positivity)
  rw [Real.log_mul hε.ne' (by positivity)] at h
  linarith

/-- `log x ^ 2 ≤ 16 √x` for `x ≥ 1`. -/
lemma log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  set s1 := Real.sqrt x with hs1
  set s2 := Real.sqrt s1 with hs2
  have p1 : 0 < s1 := Real.sqrt_pos.2 (by linarith)
  have p2 : 0 < s2 := Real.sqrt_pos.2 p1
  have q1 : s1 * s1 = x := Real.mul_self_sqrt (by linarith)
  have q2 : s2 * s2 = s1 := Real.mul_self_sqrt p1.le
  have l1 : Real.log x = 2 * Real.log s1 := by
    rw [hs1, Real.log_sqrt (by linarith)]; ring
  have l2 : Real.log s1 = 2 * Real.log s2 := by
    rw [hs2, Real.log_sqrt p1.le]; ring
  have h := Real.log_le_sub_one_of_pos p2
  have hl : Real.log x ≤ 4 * s2 := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  calc Real.log x ^ 2 ≤ (4 * s2) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    _ = 16 * s1 := by nlinarith

/-- `exp (a log² x)` is absorbed by `exp (16 a √x)` for `x ≥ 1`, `a ≥ 0`. -/
lemma exp_mul_log_sq_le {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) :
    Real.exp (a * Real.log x ^ 2) ≤ Real.exp ((16 * a) * Real.sqrt x) :=
  Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (log_sq_le_sqrt hx) ha])

/-- `t² ≤ exp t` for `t ≥ 0`. -/
lemma sq_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ Real.exp t := by
  have h := Real.quadratic_le_exp_of_nonneg (x := t / 2) (by positivity)
  have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have : t ≤ 1 + t / 2 + (t / 2) ^ 2 / 2 := by nlinarith [sq_nonneg (t - 2)]
  nlinarith

/-- `log x ≤ √x` for `x > 0`. -/
lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (x := Real.sqrt x / 2) (by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h
  have := Real.log_two_lt_d9
  linarith

/-- Square-root term of `qpoly_log_ineq`: `2 c √(r+1) ≤ (k/8) r + D₂` for `k > 0`. -/
lemma qpoly_sqrt_bound {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) :
    ∃ D₂ : ℝ, ∀ r : ℝ, 1 ≤ r → 2 * (c * Real.sqrt (r + 1)) ≤ k / 8 * r + D₂ := by
  set ε : ℝ := k / (16 * (c + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεk : ε ≤ k / 8 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ k * c := mul_nonneg hk.le hc
    nlinarith
  refine ⟨ε + c ^ 2 / ε, fun r hr => ?_⟩
  set t := Real.sqrt (r + 1) with ht
  have tt : t * t = r + 1 := Real.mul_self_sqrt (by linarith)
  have h1 : 2 * c * t ≤ ε * (r + 1) + c ^ 2 / ε := by
    have : 2 * c * t - ε * (r + 1) ≤ c ^ 2 / ε := by
      rw [le_div_iff₀ hε0, ← tt]; nlinarith [sq_nonneg (ε * t - c)]
    linarith
  have : ε * r ≤ k / 8 * r := by gcongr
  nlinarith

/-- Logarithmic term of `qpoly_log_ineq`: `2 (c (log (r+1) / k) + c) ≤ (k/16) r + E₁`. -/
lemma qpoly_log_bound {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) :
    ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ r : ℝ, 1 ≤ r →
      2 * (c * (Real.log (r + 1) / k) + c) ≤ k / 16 * r + E₁ := by
  set ε' : ℝ := k ^ 2 / (32 * (c + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'c : 2 * c * (ε' / k) ≤ k / 16 := by
    have e : ε' / k = k / (32 * (c + 1)) := by rw [hε']; field_simp
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set D' : ℝ := ε' - 1 - Real.log ε' with hD'
  have hD'0 : 0 ≤ D' := by
    have := Real.log_le_sub_one_of_pos hε'0; rw [hD']; linarith
  refine ⟨2 * c * (D' / k) + 2 * c, by positivity, fun r hr => ?_⟩
  have h := log_add_one_le_aux hε'0 (r := r) (by linarith)
  have e : 2 * (c * (Real.log (r + 1) / k) + c) =
      2 * c * (Real.log (r + 1) / k) + 2 * c := by ring
  have h1 : Real.log (r + 1) / k ≤ (ε' * r + D') / k :=
    div_le_div_of_nonneg_right h hk.le
  have h2 : 2 * c * (Real.log (r + 1) / k) ≤ 2 * c * ((ε' * r + D') / k) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : 2 * c * ((ε' * r + D') / k) = 2 * c * (ε' / k) * r + 2 * c * (D' / k) := by
    field_simp
  have : 2 * c * (ε' / k) * r ≤ k / 16 * r := by gcongr
  rw [e]; linarith

/-- Product term of `qpoly_log_ineq`: if `0 ≤ E ≤ (k/16) r + E₁` then
`E log (L+1) ≤ (r k / 8) L + D₁`. -/
lemma qpoly_prod_bound {k E₁ : ℝ} (hk : 0 < k) (hE₁0 : 0 ≤ E₁) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∀ r L E : ℝ, 1 ≤ r → 1 ≤ L → 0 ≤ E → E ≤ k / 16 * r + E₁ →
      E * Real.log (L + 1) ≤ r * k / 8 * L + D₁ := by
  set E₀ : ℝ := 2 * E₁ + 1 with hE₀
  have hE₀0 : 0 < E₀ := by positivity
  set δ : ℝ := k / (16 * E₀) with hδ
  have hδ0 : 0 < δ := by positivity
  have hE₀δ : E₀ * δ = k / 16 := by rw [hδ]; field_simp [hE₀0.ne']
  set D₁ : ℝ := E₀ * |1 + Real.log δ| with hD₁
  refine ⟨D₁, by positivity, fun r L E hr hL hE0 hEle => ?_⟩
  have hlogL : Real.log (L + 1) ≤ L := by
    have := Real.log_le_sub_one_of_pos (x := L + 1) (by linarith); linarith
  have hlogL0 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  by_cases h : E ≤ r * k / 8
  · calc E * Real.log (L + 1) ≤ (r * k / 8) * L :=
          mul_le_mul h hlogL hlogL0 (by positivity)
      _ ≤ _ := by have : 0 ≤ D₁ := by positivity
                  linarith
  · rw [not_le] at h
    have hEE : E ≤ E₀ := by nlinarith
    have h1 : Real.log (L + 1) ≤ δ * (L + 1) - 1 - Real.log δ := by
      have := Real.log_le_sub_one_of_pos (x := δ * (L + 1)) (by positivity)
      rw [Real.log_mul hδ0.ne' (by positivity)] at this
      linarith
    have h2 : -1 - Real.log δ ≤ |1 + Real.log δ| := by
      have := neg_le_abs (1 + Real.log δ); linarith
    calc E * Real.log (L + 1) ≤ E₀ * Real.log (L + 1) :=
          mul_le_mul_of_nonneg_right hEE hlogL0
      _ ≤ E₀ * (δ * (L + 1) + |1 + Real.log δ|) :=
          mul_le_mul_of_nonneg_left (by linarith) hE₀0.le
      _ = (E₀ * δ) * (L + 1) + D₁ := by rw [hD₁]; ring
      _ = k / 16 * (L + 1) + D₁ := by rw [hE₀δ]
      _ ≤ r * k / 8 * L + D₁ := by
        have h1 : k / 16 * (L + 1) ≤ k / 8 * L := by nlinarith
        have h2 : k / 8 * L ≤ r * k / 8 * L := by
          have : 0 ≤ k / 8 * L := by positivity
          nlinarith
        linarith

/-- The core logarithmic inequality behind `qpoly_sq_le`. -/
lemma qpoly_log_ineq {c : ℝ} (hc : 0 ≤ c) :
    ∃ D : ℝ, ∀ r L : ℝ, 1 ≤ r → 1 ≤ L →
      2 * (c * Real.sqrt (r + 1) +
        Real.log (L + 1) * (c * (Real.log (r + 1) / Real.log 2) + c)) ≤
        (L * Real.log 2) * (r / 4) + D := by
  have hk : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨D₂, hD₂⟩ := qpoly_sqrt_bound hc hk
  obtain ⟨E₁, hE₁0, hE₁⟩ := qpoly_log_bound hc hk
  obtain ⟨D₁, hD₁0, hD₁⟩ := qpoly_prod_bound hk hE₁0
  refine ⟨D₁ + D₂, fun r L hr hL => ?_⟩
  have F1 := hD₂ r hr
  have hE0 : 0 ≤ 2 * (c * (Real.log (r + 1) / Real.log 2) + c) := by
    have : 0 ≤ Real.log (r + 1) := Real.log_nonneg (by linarith)
    positivity
  have F2 := hD₁ r L _ hr hL hE0 (hE₁ r hr)
  have rk0 : 0 ≤ r * Real.log 2 := by positivity
  nlinarith [mul_nonneg rk0 (sub_nonneg.2 hL)]

/-- **Key arithmetic**: `qpoly c r Q ^ 2 ≤ C * Q ^ (r / 4)` for `r ≥ 1`, `Q ≥ 2`. -/
theorem qpoly_sq_le {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r Q : ℝ, 1 ≤ r → 2 ≤ Q → qpoly c r Q ^ 2 ≤ C * Q ^ (r / 4) := by
  obtain ⟨D, hD⟩ := qpoly_log_ineq hc
  refine ⟨Real.exp D, Real.exp_pos _, fun r Q hr hQ => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hL : 1 ≤ Real.logb 2 Q := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hQ
  have h := hD r (Real.logb 2 Q) hr hL
  have hpos : 0 < Real.logb 2 Q + 1 := by linarith
  have e1 : qpoly c r Q = Real.exp (c * Real.sqrt (r + 1) +
      Real.log (Real.logb 2 Q + 1) * (c * (Real.log (r + 1) / Real.log 2) + c)) := by
    unfold qpoly
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]; rfl
  have e2 : Q ^ (r / 4) = Real.exp ((Real.logb 2 Q * Real.log 2) * (r / 4)) := by
    rw [Real.rpow_def_of_pos hQ0]
    congr 1
    rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
  rw [e1, e2, sq, ← Real.exp_add, mul_comm, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-- `qpoly` is at least `1` for `c, n ≥ 0`, `Q ≥ 1`. -/
lemma one_le_qpoly {c n Q : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hQ : 1 ≤ Q) : 1 ≤ qpoly c n Q := by
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  unfold qpoly
  have e1 : 1 ≤ Real.exp (c * Real.sqrt (n + 1)) :=
    Real.one_le_exp (by positivity)
  have e2 : 1 ≤ (Real.logb 2 Q + 1) ^ (c * Real.logb 2 (n + 1) + c) :=
    Real.one_le_rpow (by linarith) (by positivity)
  nlinarith

/-- Re-parametrising the rank: if `n' + 1 ≤ k (n + 1)` then `qpoly c n' Q ≤ qpoly (c (k+1)) n Q`. -/
lemma qpoly_comp_le {c n n' Q k : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hn' : 0 ≤ n') (hk : 1 ≤ k)
    (hnn : n' + 1 ≤ k * (n + 1)) (hQ : 1 ≤ Q) : qpoly c n' Q ≤ qpoly (c * (k + 1)) n Q := by
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hs0 := Real.sqrt_nonneg (n + 1)
  have hsq : Real.sqrt (n' + 1) ≤ k * Real.sqrt (n + 1) := by
    calc Real.sqrt (n' + 1) ≤ Real.sqrt (k * (n + 1)) := Real.sqrt_le_sqrt hnn
      _ = Real.sqrt k * Real.sqrt (n + 1) := Real.sqrt_mul (by linarith) _
      _ ≤ k * Real.sqrt (n + 1) := by
          apply mul_le_mul_of_nonneg_right _ hs0
          calc Real.sqrt k ≤ Real.sqrt (k ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = k := Real.sqrt_sq (by linarith)
  have hlog : Real.logb 2 (n' + 1) ≤ k + Real.logb 2 (n + 1) := by
    have h1 : Real.logb 2 (n' + 1) ≤ Real.logb 2 (k * (n + 1)) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) hnn
    rw [Real.logb_mul (by linarith) (by linarith)] at h1
    have h2 : Real.logb 2 k ≤ k := by
      have := Real.log_le_sub_one_of_pos (show 0 < k / 2 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at this
      have h4 := Real.log_two_gt_d9
      have h5 := Real.log_two_lt_d9
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith
    linarith
  unfold qpoly
  apply mul_le_mul
  · apply Real.exp_le_exp.2
    nlinarith
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_left hlog hc, mul_nonneg (mul_nonneg hc (by linarith : 0 ≤ k)) h2'])
  · have : 0 ≤ Real.logb 2 Q + 1 := by linarith
    positivity
  · positivity

/-- `n^6 (log₂ Q + 1) ≤ C · qpoly 1 n Q`. -/
lemma pow6_mul_logb_le_qpoly :
    ∃ C : ℝ, 0 < C ∧ ∀ n Q : ℝ, 0 ≤ n → 1 ≤ Q →
      n ^ 6 * (Real.logb 2 Q + 1) ≤ C * qpoly 1 n Q := by
  obtain ⟨C, hC, h⟩ := pow_mul_pow_le_qpoly (c := 1) one_pos 6 1 (by norm_num)
  refine ⟨C, hC, fun n Q hn hQ => ?_⟩
  have := h n Q hn hQ
  have h3' := logb_two_nonneg_of_one_le hQ
  have : n ^ 6 ≤ (n + 1) ^ 6 := pow_le_pow_left₀ hn (by linarith) 6
  have h1 := h n Q hn hQ
  rw [pow_one] at h1
  nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ Real.logb 2 Q + 1)]

/-- `qpoly c n (Q^2) ≤ qpoly (2c) n Q` (unitary groups over `𝔽_{q²}`). -/
lemma qpoly_sq_Q_le {c n Q : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hQ : 1 ≤ Q) :
    qpoly c n (Q ^ 2) ≤ qpoly (2 * c) n Q := by
  have h3' := logb_two_nonneg_of_one_le hQ
  have h2' : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hs0 := Real.sqrt_nonneg (n + 1)
  have hl : Real.logb 2 (Q ^ 2) = 2 * Real.logb 2 Q := by
    rw [pow_two, Real.logb_mul (by linarith) (by linarith)]; ring
  have hb : Real.logb 2 (Q ^ 2) + 1 ≤ (Real.logb 2 Q + 1) ^ 2 := by rw [hl]; nlinarith
  have hb0 : 0 ≤ Real.logb 2 (Q ^ 2) + 1 := by rw [hl]; linarith
  unfold qpoly
  apply mul_le_mul
  · exact Real.exp_le_exp.2 (by nlinarith)
  · calc (Real.logb 2 (Q ^ 2) + 1) ^ (c * Real.logb 2 (n + 1) + c)
        ≤ ((Real.logb 2 Q + 1) ^ 2) ^ (c * Real.logb 2 (n + 1) + c) :=
          Real.rpow_le_rpow hb0 hb (by positivity)
      _ = (Real.logb 2 Q + 1) ^ (2 * (c * Real.logb 2 (n + 1) + c)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  · have : 0 ≤ Real.logb 2 (Q ^ 2) + 1 := hb0
    positivity
  · positivity

end RandomGeneration
