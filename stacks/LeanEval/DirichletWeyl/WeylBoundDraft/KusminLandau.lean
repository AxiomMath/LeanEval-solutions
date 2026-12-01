module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.KusminLandau

open Complex

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((2 * Real.pi * u : ℝ) * I)
noncomputable def cotangent (u : ℝ) : ℝ := Real.cos (Real.pi * u) / Real.sin (Real.pi * u)
noncomputable def coefficient (u : ℝ) : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((-cotangent u / 2 : ℝ) : ℂ) * I

theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := by simp [phase, Complex.norm_exp, mul_re]

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I =
    (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem sin_pi_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < Real.sin (Real.pi * u) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

theorem sin_pi_lower {δ u : ℝ} (hδ : 0 < δ) (hu0 : δ ≤ u) (hu1 : u ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * u) := by
  have hpiece {v : ℝ} (hv0 : δ ≤ v) (hv1 : v ≤ 1 / 2) :
      2 * δ ≤ Real.sin (Real.pi * v) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hδ.trans_le hv0).le)
      (by nlinarith [Real.pi_pos] : Real.pi * v ≤ Real.pi / 2)
    have he : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp
    rw [he] at h
    linarith
  by_cases hu : u ≤ 1 / 2
  · exact hpiece hu0 hu
  · have h := hpiece (v := 1 - u) (by linarith) (by linarith)
    have he : Real.pi * (1 - u) = Real.pi - Real.pi * u := by ring
    simpa only [he, Real.sin_pi_sub] using h

theorem cotangent_antitone : AntitoneOn cotangent (Set.Ioo 0 1) := by
  intro u hu v hv huv
  have hsu := sin_pi_pos hu.1 hu.2
  have hsv := sin_pi_pos hv.1 hv.2
  apply (div_le_div_iff₀ hsv hsu).mpr
  have hs : 0 ≤ Real.sin (Real.pi * v - Real.pi * u) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos, hu.1, hv.2]
  rw [Real.sin_sub] at hs
  nlinarith

theorem abs_cotangent_le {δ u : ℝ} (hδ : 0 < δ) (hu0 : δ ≤ u) (hu1 : u ≤ 1 - δ) :
    |cotangent u| ≤ 1 / (2 * δ) := by
  have hs := sin_pi_lower hδ hu0 hu1
  have hsp : 0 < Real.sin (Real.pi * u) := by linarith
  unfold cotangent
  rw [abs_div, abs_of_pos hsp]
  exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (by positivity) hs

theorem coefficient_inverse {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (phase u - 1) * coefficient u = 1 := by
  have hs := (sin_pi_pos hu0 hu1).ne'
  have he : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  unfold phase coefficient
  rw [Complex.exp_ofReal_mul_I, he]
  apply Complex.ext <;> simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im,
    ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  · unfold cotangent
    rw [Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
  · unfold cotangent
    rw [Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    linear_combination -2 * Real.cos (Real.pi * u) * (Real.sin_sq_add_cos_sq (Real.pi * u))

theorem norm_coefficient_le {δ u : ℝ} (hδ : 0 < δ) (hu0 : δ ≤ u) (hu1 : u ≤ 1 - δ) :
    ‖coefficient u‖ ≤ 1 / 2 + 1 / (4 * δ) := by
  have hc := abs_cotangent_le hδ hu0 hu1
  calc
    ‖coefficient u‖ ≤ ‖((-1 / 2 : ℝ) : ℂ)‖ + ‖((-cotangent u / 2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = 1 / 2 + |cotangent u| / 2 := by
      simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg]
      norm_num
    _ ≤ 1 / 2 + (1 / (2 * δ)) / 2 := by gcongr
    _ = _ := by ring

theorem norm_coefficient_sub (u v : ℝ) :
    ‖coefficient u - coefficient v‖ = |cotangent u - cotangent v| / 2 := by
  have he : coefficient u - coefficient v = -I / 2 * ((cotangent u - cotangent v : ℝ) : ℂ) := by
    unfold coefficient
    push_cast
    ring
  rw [he, norm_mul, norm_div, norm_neg, norm_I, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem sum_telescoping (z b : ℕ → ℂ) (L : ℕ) :
    (∑ n ∈ Finset.range (L + 1), b n * (z (n + 1) - z n)) =
      b L * z (L + 1) - b 0 * z 0 -
        ∑ n ∈ Finset.range L, (b (n + 1) - b n) * z (n + 1) := by
  induction L with
  | zero => simp; ring
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem sum_abs_diff {c : ℕ → ℝ} {L : ℕ}
    (hc : MonotoneOn c (Set.Icc 0 L) ∨ AntitoneOn c (Set.Icc 0 L)) :
    (∑ n ∈ Finset.range L, |c (n + 1) - c n|) = |c L - c 0| := by
  rcases hc with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.mpr (hc (by simp) (by simp) (by omega)))]
    convert Finset.sum_range_sub c L using 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [abs_of_nonneg (sub_nonneg.mpr (hc (by have := Finset.mem_range.mp hn; simp; omega)
      (by have := Finset.mem_range.mp hn; simp; omega) (by omega)))]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hc (by simp) (by simp) (by omega)))]
    have he := Finset.sum_range_sub' c L
    convert he using 1
    · apply Finset.sum_congr rfl
      intro n hn
      rw [abs_of_nonpos (sub_nonpos.mpr (hc (by have := Finset.mem_range.mp hn; simp; omega)
        (by have := Finset.mem_range.mp hn; simp; omega) (by omega)))]
      ring
    · ring

/-- Kusmin–Landau for a finite sequence with monotone phase increments. -/
theorem sequence_bound (a : ℕ → ℝ) (L : ℕ) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hbound : ∀ n ≤ L, (k : ℝ) + δ ≤ a (n + 1) - a n ∧
      a (n + 1) - a n ≤ (k : ℝ) + 1 - δ)
    (hmono : MonotoneOn (fun n => a (n + 1) - a n) (Set.Icc 0 L) ∨
      AntitoneOn (fun n => a (n + 1) - a n) (Set.Icc 0 L)) :
    ‖∑ n ∈ Finset.range (L + 1), phase (a n)‖ ≤ 2 / δ := by
  let d : ℕ → ℝ := fun n => a (n + 1) - a n - k
  let b : ℕ → ℂ := fun n => coefficient (d n)
  let c : ℕ → ℝ := fun n => cotangent (d n)
  have hd (n : ℕ) (hn : n ≤ L) : δ ≤ d n ∧ d n ≤ 1 - δ := by
    have hh := hbound n hn
    dsimp [d]
    constructor <;> linarith [hh.1, hh.2]
  have hdmem (n : ℕ) (hn : n ≤ L) : d n ∈ Set.Ioo 0 1 := by
    have hh := hd n hn
    constructor <;> linarith [hh.1, hh.2]
  have hcm : MonotoneOn c (Set.Icc 0 L) ∨ AntitoneOn c (Set.Icc 0 L) := by
    rcases hmono with hm | hm
    · right
      intro i hi j hj hij
      exact cotangent_antitone (hdmem i hi.2) (hdmem j hj.2) (sub_le_sub_right (hm hi hj hij) _)
    · left
      intro i hi j hj hij
      exact cotangent_antitone (hdmem j hj.2) (hdmem i hi.2) (sub_le_sub_right (hm hi hj hij) _)
  have hb (n : ℕ) (hn : n ≤ L) : ‖b n‖ ≤ 1 / 2 + 1 / (4 * δ) :=
    norm_coefficient_le hδ (hd n hn).1 (hd n hn).2
  have hc (n : ℕ) (hn : n ≤ L) : |c n| ≤ 1 / (2 * δ) :=
    abs_cotangent_le hδ (hd n hn).1 (hd n hn).2
  have hvar : (∑ n ∈ Finset.range L, ‖b (n + 1) - b n‖) ≤ 1 / (2 * δ) := by
    calc
      _ = |c L - c 0| / 2 := by
        simp only [b, norm_coefficient_sub]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact congrArg (fun x : ℝ => x * (2 : ℝ)⁻¹) (sum_abs_diff hcm)
      _ ≤ (|c L| + |c 0|) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact norm_sub_le (c L) (c 0)
      _ ≤ (1 / (2 * δ) + 1 / (2 * δ)) / 2 := by gcongr <;> exact hc _ (by omega)
      _ = _ := by ring
  have hlink (n : ℕ) (hn : n ≤ L) :
      b n * (phase (a (n + 1)) - phase (a n)) = phase (a n) := by
    have he : phase (a (n + 1)) = phase (a n) * phase (d n) := by
      rw [show a (n + 1) = (a n + d n) + (k : ℝ) by dsimp [d]; ring,
        phase_add, phase_add, phase_int, mul_one]
    rw [he]
    calc
      _ = phase (a n) * ((phase (d n) - 1) * coefficient (d n)) := by dsimp [b]; ring
      _ = _ := by rw [coefficient_inverse (hdmem n hn).1 (hdmem n hn).2, mul_one]
  have hsum : (∑ n ∈ Finset.range (L + 1), phase (a n)) =
      b L * phase (a (L + 1)) - b 0 * phase (a 0) -
        ∑ n ∈ Finset.range L, (b (n + 1) - b n) * phase (a (n + 1)) := by
    calc
      _ = ∑ n ∈ Finset.range (L + 1), b n * (phase (a (n + 1)) - phase (a n)) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (hlink n (by have := Finset.mem_range.mp hn; omega)).symm
      _ = _ := sum_telescoping (fun n => phase (a n)) b L
  rw [hsum]
  calc
    _ ≤ ‖b L * phase (a (L + 1)) - b 0 * phase (a 0)‖ +
        ‖∑ n ∈ Finset.range L, (b (n + 1) - b n) * phase (a (n + 1))‖ := norm_sub_le _ _
    _ ≤ (‖b L * phase (a (L + 1))‖ + ‖b 0 * phase (a 0)‖) +
        ∑ n ∈ Finset.range L, ‖(b (n + 1) - b n) * phase (a (n + 1))‖ :=
      add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ = ‖b L‖ + ‖b 0‖ + ∑ n ∈ Finset.range L, ‖b (n + 1) - b n‖ := by
      simp only [norm_mul, norm_phase, mul_one]
    _ ≤ (1 / 2 + 1 / (4 * δ)) + (1 / 2 + 1 / (4 * δ)) + 1 / (2 * δ) :=
      add_le_add (add_le_add (hb L le_rfl) (hb 0 (Nat.zero_le L))) hvar
    _ = 1 + 1 / δ := by ring
    _ ≤ 2 / δ := by
      have hinv : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      rw [show 2 / δ = 1 / δ + 1 / δ by ring]
      linarith

theorem exists_deriv_increment (f : ℝ → ℝ) {M N n : ℕ} (hnM : M ≤ n) (hnN : n ≤ N)
    (hf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x) :
    ∃ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), deriv f x = f ((n : ℝ) + 1) - f n := by
  have hsub : Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Icc (M : ℝ) ((N : ℝ) + 1) := by
    have hM : (M : ℝ) ≤ n := by exact_mod_cast hnM
    have hN : (n : ℝ) ≤ N := by exact_mod_cast hnN
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hc : ContinuousOn f (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx => (hf x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (by linarith) hc hd
  exact ⟨x, hx, by simpa using he⟩

/-- Local first-derivative test; either direction of monotonicity is allowed. -/
theorem first_derivative_bound (f : ℝ → ℝ) {M N : ℕ} (hMN : M ≤ N) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x)
    (hbound : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1),
      (k : ℝ) + δ ≤ deriv f x ∧ deriv f x ≤ (k : ℝ) + 1 - δ)
    (hmono : MonotoneOn (deriv f) (Set.Icc (M : ℝ) ((N : ℝ) + 1)) ∨
      AntitoneOn (deriv f) (Set.Icc (M : ℝ) ((N : ℝ) + 1))) :
    ‖∑ n ∈ Finset.Icc M N, phase (f n)‖ ≤ 2 / δ := by
  let a : ℕ → ℝ := fun n => f ((M + n : ℕ) : ℝ)
  let L : ℕ := N - M
  have hw (n : ℕ) (hn : n ≤ L) :
      ∃ x ∈ Set.Ioo ((M + n : ℕ) : ℝ) (((M + n : ℕ) : ℝ) + 1),
        deriv f x = a (n + 1) - a n := by
    obtain ⟨x, hx, he⟩ := exists_deriv_increment f (n := M + n) (by omega)
      (by dsimp [L] at hn; omega) hf
    exact ⟨x, hx, by simpa only [a, Nat.cast_add, Nat.cast_one, add_assoc] using he⟩
  have hmem {n : ℕ} (hn : n ≤ L) {x : ℝ}
      (hx : x ∈ Set.Ioo ((M + n : ℕ) : ℝ) (((M + n : ℕ) : ℝ) + 1)) :
      x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1) := by
    have hmn : M + n ≤ N := by dsimp [L] at hn; omega
    have hnN : ((M + n : ℕ) : ℝ) ≤ N := by exact_mod_cast hmn
    have hnM : (M : ℝ) ≤ ((M + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M n
    constructor <;> linarith [hx.1, hx.2]
  have hb : ∀ n ≤ L, (k : ℝ) + δ ≤ a (n + 1) - a n ∧
      a (n + 1) - a n ≤ (k : ℝ) + 1 - δ := by
    intro n hn
    obtain ⟨x, hx, he⟩ := hw n hn
    rw [← he]
    exact hbound x (hmem hn hx)
  have hc : MonotoneOn (fun n => a (n + 1) - a n) (Set.Icc 0 L) ∨
      AntitoneOn (fun n => a (n + 1) - a n) (Set.Icc 0 L) := by
    rcases hmono with hm | hm
    · left
      intro i hi j hj hij
      by_cases heq : i = j
      · subst j; rfl
      obtain ⟨x, hx, hex⟩ := hw i hi.2
      obtain ⟨y, hy, hey⟩ := hw j hj.2
      have hstep : ((M + i : ℕ) : ℝ) + 1 ≤ ((M + j : ℕ) : ℝ) := by
        exact_mod_cast (show M + i + 1 ≤ M + j by omega)
      dsimp only
      rw [← hex, ← hey]
      exact hm (hmem hi.2 hx) (hmem hj.2 hy) (by linarith [hx.2, hy.1])
    · right
      intro i hi j hj hij
      by_cases heq : i = j
      · subst j; rfl
      obtain ⟨x, hx, hex⟩ := hw i hi.2
      obtain ⟨y, hy, hey⟩ := hw j hj.2
      have hstep : ((M + i : ℕ) : ℝ) + 1 ≤ ((M + j : ℕ) : ℝ) := by
        exact_mod_cast (show M + i + 1 ≤ M + j by omega)
      dsimp only
      rw [← hex, ← hey]
      exact hm (hmem hi.2 hx) (hmem hj.2 hy) (by linarith [hx.2, hy.1])
  have he : (∑ n ∈ Finset.Icc M N, phase (f n)) =
      ∑ n ∈ Finset.range (L + 1), phase (a n) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hlength : Order.succ N - M = L + 1 := by dsimp [L]; omega
    rw [hlength]
  rw [he]
  exact sequence_bound a L k hδ hδhalf hb hc

/-- The usual open-neighborhood form of Kusmin–Landau, with absolute constant two. -/
theorem kusmin_landau : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∀ (k : ℤ) (M N : ℕ), M < N → ∀ (f : ℝ → ℝ) (U : Set ℝ),
      IsOpen U → Set.Icc (M : ℝ) ((N : ℝ) + 1) ⊆ U → DifferentiableOn ℝ f U →
      (MonotoneOn (deriv f) U ∨ AntitoneOn (deriv f) U) →
      (∀ x ∈ U, (k : ℝ) + δ ≤ deriv f x ∧ deriv f x ≤ (k : ℝ) + 1 - δ) →
      ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * I * (f n : ℝ))‖ ≤ C / δ := by
  refine ⟨2, by norm_num, ?_⟩
  intro δ hδ hδhalf k M N hMN f U hU hsub hf hm hb
  have hd : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x :=
    fun x hx => hf.differentiableAt (hU.mem_nhds (hsub hx))
  have hm' : MonotoneOn (deriv f) (Set.Icc (M : ℝ) ((N : ℝ) + 1)) ∨
      AntitoneOn (deriv f) (Set.Icc (M : ℝ) ((N : ℝ) + 1)) := by
    exact hm.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  have h := first_derivative_bound f hMN.le k hδ hδhalf hd (fun x hx => hb x (hsub hx)) hm'
  convert h using 1
  congr 2
  funext n
  unfold phase
  congr 1
  push_cast
  ring

end DirichletWeylBound.KusminLandau
