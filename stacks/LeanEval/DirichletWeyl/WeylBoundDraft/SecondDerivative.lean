module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KusminLandau
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SecondDerivative

open KusminLandau

/-- A finite order-convex set of natural numbers is an interval. -/
theorem eq_Icc_of_connected (s : Finset ℕ) (hs : s.Nonempty)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ n, i ≤ n → n ≤ j → n ∈ s) :
    s = Finset.Icc (s.min' hs) (s.max' hs) := by
  ext n
  constructor
  · intro hn
    exact Finset.mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
  · intro hn
    exact hc _ (s.min'_mem hs) _ (s.max'_mem hs) n
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-- Spacing bounds the number of points in a real interval. -/
theorem card_le_of_spacing (s : Finset ℕ) (d : ℕ → ℝ) {μ u v : ℝ} (hμ : 0 < μ)
    (hspace : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → μ * ((j : ℝ) - i) ≤ d j - d i)
    (hb : ∀ n ∈ s, u ≤ d n ∧ d n ≤ v) (huv : u ≤ v) :
    (s.card : ℝ) ≤ (v - u) / μ + 1 := by
  classical
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    let j := s.max' hs
    have hi : i ∈ s := s.min'_mem hs
    have hj : j ∈ s := s.max'_mem hs
    have hij : i ≤ j := s.min'_le_max' hs
    have hsub : s ⊆ Finset.Icc i j := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcr : (s.card : ℝ) ≤ (j : ℝ) - i + 1 := by
      have he : j + 1 - i = j - i + 1 := by omega
      rw [he] at hc
      exact_mod_cast hc
    have hd := hspace i hi j hj hij
    have hd' : (j : ℝ) - i ≤ (v - u) / μ := by
      apply (le_div_iff₀ hμ).mpr
      nlinarith [hb i hi, hb j hj]
    linarith
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [he, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Kusmin--Landau on a connected finite subset of a natural interval. -/
theorem good_block_bound (a : ℕ → ℝ) (s : Finset ℕ) {L : ℕ} (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hsub : s ⊆ Finset.range (L + 1))
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ n, i ≤ n → n ≤ j → n ∈ s)
    (hm : MonotoneOn (fun n => a (n + 1) - a n) (Set.Icc 0 L))
    (hb : ∀ n ∈ s, (k : ℝ) + δ ≤ a (n + 1) - a n ∧
      a (n + 1) - a n ≤ (k : ℝ) + 1 - δ) :
    ‖∑ n ∈ s, phase (a n)‖ ≤ 2 / δ := by
  classical
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    let j := s.max' hs
    have hi : i ∈ s := s.min'_mem hs
    have hj : j ∈ s := s.max'_mem hs
    have hij : i ≤ j := s.min'_le_max' hs
    have he : s = Finset.Icc i j := eq_Icc_of_connected s hs hc
    have hmem (n : ℕ) (hn : n ≤ j - i) : i + n ∈ s := by
      rw [he]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb' : ∀ n ≤ j - i, (k : ℝ) + δ ≤ a (i + (n + 1)) - a (i + n) ∧
        a (i + (n + 1)) - a (i + n) ≤ (k : ℝ) + 1 - δ := by
      intro n hn
      simpa only [Nat.add_assoc] using hb (i + n) (hmem n hn)
    have hm' : MonotoneOn (fun n => a (i + (n + 1)) - a (i + n)) (Set.Icc 0 (j-i)) := by
      intro n hn m hm' hnm
      have hnL : i + n ≤ L := by have := Finset.mem_range.mp (hsub (hmem n hn.2)); omega
      have hmL : i + m ≤ L := by have := Finset.mem_range.mp (hsub (hmem m hm'.2)); omega
      simpa only [Nat.add_assoc] using hm ⟨by omega, hnL⟩ ⟨by omega, hmL⟩ (by omega : i + n ≤ i + m)
    have ht := sequence_bound (fun n => a (i+n)) (j-i) k hδ hδhalf hb' (Or.inl hm')
    have hsum : (∑ n ∈ s, phase (a n)) = ∑ n ∈ Finset.range (j-i+1), phase (a (i+n)) := by
      rw [he, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hlength : Order.succ j - i = j - i + 1 := by
        change j + 1 - i = j - i + 1
        omega
      rw [hlength]
    rw [hsum]
    exact ht
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.sum_empty, norm_zero]
    positivity

/-- A shifted integer cell contains one short exceptional band and one good block. -/
theorem cell_bound (a : ℕ → ℝ) (L : ℕ) (k : ℤ) {δ μ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hspace : ∀ i ≤ L, ∀ j ≤ L, i ≤ j →
      μ * ((j : ℝ) - i) ≤ (a (j + 1) - a j) - (a (i + 1) - a i)) :
    ‖∑ n ∈ (Finset.range (L + 1)).filter
      (fun n => ⌊a (n + 1) - a n + δ⌋ = k), phase (a n)‖ ≤ 2 * δ / μ + 1 + 2 / δ := by
  classical
  let d : ℕ → ℝ := fun n => a (n + 1) - a n
  let s := (Finset.range (L + 1)).filter (fun n => ⌊d n + δ⌋ = k)
  let b := s.filter (fun n => d n < (k : ℝ) + δ)
  let g := s.filter (fun n => ¬d n < (k : ℝ) + δ)
  have hs {n : ℕ} (hn : n ∈ s) : n ≤ L ∧ (k : ℝ) - δ ≤ d n ∧ d n < (k : ℝ) + 1 - δ := by
    obtain ⟨hn, hk⟩ := Finset.mem_filter.mp hn
    have hf := Int.floor_eq_iff.mp hk
    refine ⟨by have := Finset.mem_range.mp hn; omega, ?_, ?_⟩ <;> linarith [hf.1, hf.2]
  have hm : MonotoneOn d (Set.Icc 0 L) := by
    intro i hi j hj hij
    have h := hspace i hi.2 j hj.2 hij
    have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp [d]
    nlinarith
  have hb : (b.card : ℝ) ≤ 2 * δ / μ + 1 := by
    have hh := card_le_of_spacing b d hμ (u := (k : ℝ) - δ) (v := (k : ℝ) + δ)
      (fun i hi j hj hij => hspace i (hs (Finset.mem_filter.mp hi).1).1 j
        (hs (Finset.mem_filter.mp hj).1).1 hij)
      (fun n hn => ⟨(hs (Finset.mem_filter.mp hn).1).2.1, (Finset.mem_filter.mp hn).2.le⟩)
      (by linarith)
    convert hh using 1
    ring
  have hgmem {n : ℕ} (hn : n ∈ g) :
      n ≤ L ∧ (k : ℝ) + δ ≤ d n ∧ d n ≤ (k : ℝ) + 1 - δ := by
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    exact ⟨(hs hn).1, le_of_not_gt hd, (hs hn).2.2.le⟩
  have hgc : ∀ i ∈ g, ∀ j ∈ g, ∀ n, i ≤ n → n ≤ j → n ∈ g := by
    intro i hi j hj n hin hnj
    have hni : n ≤ L := hnj.trans (hgmem hj).1
    have hdn : (k : ℝ) + δ ≤ d n :=
      (hgmem hi).2.1.trans (hm ⟨by omega, (hgmem hi).1⟩ ⟨by omega, hni⟩ hin)
    have hdj : d n ≤ d j := hm ⟨by omega, hni⟩ ⟨by omega, (hgmem hj).1⟩ hnj
    have hjlt := (hs (Finset.mem_filter.mp hj).1).2.2
    apply Finset.mem_filter.mpr
    refine ⟨?_, not_lt.mpr hdn⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), Int.floor_eq_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith
  have hg : ‖∑ n ∈ g, phase (a n)‖ ≤ 2 / δ :=
    good_block_bound a g k hδ hδhalf
      (fun n hn => Finset.mem_range.mpr (by have := (hgmem hn).1; omega))
      hgc hm (fun n hn => (hgmem hn).2)
  have hsum : (∑ n ∈ s, phase (a n)) = (∑ n ∈ b, phase (a n)) + ∑ n ∈ g, phase (a n) :=
    (Finset.sum_filter_add_sum_filter_not s (fun n => d n < (k : ℝ) + δ) (fun n => phase (a n))).symm
  change ‖∑ n ∈ s, phase (a n)‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ‖∑ n ∈ b, phase (a n)‖ + ‖∑ n ∈ g, phase (a n)‖ := norm_add_le _ _
    _ ≤ (b.card : ℝ) + 2 / δ := by
      gcongr
      calc
        _ ≤ ∑ n ∈ b, ‖phase (a n)‖ := norm_sum_le _ _
        _ = (b.card : ℝ) := by simp [norm_phase]
    _ ≤ _ := by linarith

/-- Sum the shifted cells; only total increment variation appears. -/
theorem partition_bound (a : ℕ → ℝ) (L : ℕ) {δ μ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hspace : ∀ i ≤ L, ∀ j ≤ L, i ≤ j →
      μ * ((j : ℝ) - i) ≤ (a (j + 1) - a j) - (a (i + 1) - a i)) :
    ‖∑ n ∈ Finset.range (L + 1), phase (a n)‖ ≤
      ((a (L + 1) - a L) - (a 1 - a 0) + 2) * (2 * δ / μ + 1 + 2 / δ) := by
  classical
  let d : ℕ → ℝ := fun n => a (n + 1) - a n
  let p : ℤ := ⌊d 0 + δ⌋
  let q : ℤ := ⌊d L + δ⌋
  let J := Finset.Icc p q
  have hm : MonotoneOn d (Set.Icc 0 L) := by
    intro i hi j hj hij
    have h := hspace i hi.2 j hj.2 hij
    have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp [d]
    nlinarith
  have h0L : d 0 ≤ d L := hm ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have hpq : p ≤ q := Int.floor_mono (by linarith : d 0 + δ ≤ d L + δ)
  have hmap : ∀ n ∈ Finset.range (L + 1), ⌊d n + δ⌋ ∈ J := by
    intro n hn
    have hnL : n ≤ L := by have := Finset.mem_range.mp hn; omega
    have h0n : d 0 ≤ d n := hm ⟨by omega, by omega⟩ ⟨by omega, hnL⟩ (by omega)
    have hnL' : d n ≤ d L := hm ⟨by omega, hnL⟩ ⟨by omega, by omega⟩ hnL
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have hcard : (J.card : ℝ) ≤ d L - d 0 + 2 := by
    have he : (J.card : ℝ) = (q : ℝ) + 1 - p := by
      exact_mod_cast (Int.card_Icc_of_le p q (by omega))
    rw [he]
    have hp := Int.lt_floor_add_one (d 0 + δ)
    have hq := Int.floor_le (d L + δ)
    dsimp [p, q]
    linarith
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun n => phase (a n))
  rw [← hsum]
  calc
    _ ≤ ∑ k ∈ J, ‖∑ n ∈ (Finset.range (L + 1)).filter
        (fun n => ⌊d n + δ⌋ = k), phase (a n)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ J, (2 * δ / μ + 1 + 2 / δ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact cell_bound a L k hμ hδ hδhalf hspace
    _ = (J.card : ℝ) * (2 * δ / μ + 1 + 2 / δ) := by simp; ring
    _ ≤ _ := by
      change _ ≤ (d L - d 0 + 2) * _
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Discrete second-derivative test, in terms of lower spacing and total variation. -/
theorem discrete_second_derivative (a : ℕ → ℝ) (L : ℕ) {μ A : ℝ}
    (hμ : 0 < μ) (hA : 1 ≤ A)
    (hspace : ∀ i ≤ L, ∀ j ≤ L, i ≤ j →
      μ * ((j : ℝ) - i) ≤ (a (j + 1) - a j) - (a (i + 1) - a i))
    (hspan : (a (L + 1) - a L) - (a 1 - a 0) ≤ A * μ * L) :
    ‖∑ n ∈ Finset.range (L + 1), phase (a n)‖ ≤
      16 * (A + 1) * (((L : ℝ) + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  by_cases hsmall : Real.sqrt μ ≤ 1 / 2
  · have h := partition_bound a L hμ hs hsmall hspace
    have hc : 2 * Real.sqrt μ / μ + 1 + 2 / Real.sqrt μ ≤ 5 / Real.sqrt μ := by
      have he : 2 * Real.sqrt μ / μ = 2 / Real.sqrt μ := by
        apply (div_eq_div_iff hμ.ne' hs.ne').mpr
        nlinarith
      have hi : 1 ≤ 1 / Real.sqrt μ := (le_div_iff₀ hs).mpr (by linarith)
      rw [he]
      calc
        _ ≤ 2 / Real.sqrt μ + 1 / Real.sqrt μ + 2 / Real.sqrt μ := by linarith
        _ = _ := by ring
    have hnonneg : 0 ≤ (a (L + 1) - a L) - (a 1 - a 0) + 2 := by
      have hh := hspace 0 (by omega) L (by omega) (by omega)
      simp only [Nat.cast_zero, sub_zero, zero_add] at hh
      nlinarith
    calc
      _ ≤ ((a (L + 1) - a L) - (a 1 - a 0) + 2) * (2 * Real.sqrt μ / μ + 1 + 2 / Real.sqrt μ) := h
      _ ≤ (A * μ * L + 2) * (5 / Real.sqrt μ) :=
        mul_le_mul (by linarith) hc (by positivity) (by positivity)
      _ = 5 * A * L * Real.sqrt μ + 10 / Real.sqrt μ := by
        have he : μ / Real.sqrt μ = Real.sqrt μ := (div_eq_iff hs.ne').mpr (by nlinarith)
        calc
          _ = 5 * A * L * (μ / Real.sqrt μ) + 10 / Real.sqrt μ := by ring
          _ = _ := by rw [he]
      _ ≤ _ := by
        have h1 : 5 * A * (L : ℝ) ≤ 16 * (A + 1) * ((L : ℝ) + 1) := by
          nlinarith [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ (L : ℝ) by positivity)]
        have h2 : 10 / Real.sqrt μ ≤ 16 * (A + 1) / Real.sqrt μ := by
          exact div_le_div_of_nonneg_right (by linarith) hs.le
        have h3 := mul_le_mul_of_nonneg_right h1 hs.le
        calc
          _ ≤ 16 * (A + 1) * ((L : ℝ) + 1) * Real.sqrt μ +
              16 * (A + 1) / Real.sqrt μ := add_le_add h3 h2
          _ = _ := by ring
  · have htriv : ‖∑ n ∈ Finset.range (L + 1), phase (a n)‖ ≤ (L : ℝ) + 1 := by
      calc
        _ ≤ ∑ n ∈ Finset.range (L + 1), ‖phase (a n)‖ := norm_sum_le _ _
        _ = _ := by simp [norm_phase]
    have hn : 0 ≤ (L : ℝ) + 1 := by positivity
    have ht : (L : ℝ) + 1 ≤ 2 * (((L : ℝ) + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
      nlinarith [mul_nonneg hn (show 0 ≤ Real.sqrt μ - 1 / 2 by linarith), one_div_pos.mpr hs]
    have hz : 0 ≤ ((L : ℝ) + 1) * Real.sqrt μ + 1 / Real.sqrt μ := by positivity
    exact htriv.trans (ht.trans (mul_le_mul_of_nonneg_right (by linarith) hz))

/-- Two-sided derivative bounds imply two-sided secant bounds. -/
theorem difference_bounds (f : ℝ → ℝ) {u v b B : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Set.Icc u v, b ≤ deriv f x ∧ deriv f x ≤ B) :
    b * (v - u) ≤ f v - f u ∧ f v - f u ≤ B * (v - u) := by
  rcases huv.eq_or_lt with h | h
  · subst v
    simp
  · have hc : ContinuousOn f (Set.Icc u v) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ f (Set.Ioo u v) :=
      fun x hx => (hf x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f h hc hd
    have hden : 0 < v - u := sub_pos.mpr h
    have he' : deriv f x * (v - u) = f v - f u := (eq_div_iff hden.ne').mp he
    have hb' := hb x (Set.Ioo_subset_Icc_self hx)
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb'.1) hden.le,
      mul_nonneg (sub_nonneg.mpr hb'.2) hden.le]

/-- Derivative of a unit increment. -/
theorem hasDerivAt_increment (f : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hf1 : DifferentiableAt ℝ f (x + 1)) :
    HasDerivAt (fun y => f (y + 1) - f y) (deriv f (x + 1) - deriv f x) x := by
  exact (hf1.hasDerivAt.comp_add_const x 1).fun_sub hf.hasDerivAt

/-- A local positive-second-derivative test, with an explicit constant. -/
theorem second_derivative_bound (f : ℝ → ℝ) {M N : ℕ} (hMN : M ≤ N) {μ A : ℝ}
    (hμ : 0 < μ) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x)
    (hdf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1),
      μ ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ A * μ) :
    ‖∑ n ∈ Finset.Icc M N, phase (f n)‖ ≤
      16 * (A + 1) * (((N : ℝ) - M + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
  let g : ℝ → ℝ := fun x => f (x + 1) - f x
  have hmem {x : ℝ} (hx : x ∈ Set.Icc (M : ℝ) (N : ℝ)) :
      x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1) ∧ x + 1 ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1) := by
    constructor <;> constructor <;> linarith [hx.1, hx.2]
  have hg (x : ℝ) (hx : x ∈ Set.Icc (M : ℝ) (N : ℝ)) :
      HasDerivAt g (deriv f (x + 1) - deriv f x) x :=
    hasDerivAt_increment f x (hf x (hmem hx).1) (hf (x + 1) (hmem hx).2)
  have hgb (x : ℝ) (hx : x ∈ Set.Icc (M : ℝ) (N : ℝ)) :
      μ ≤ deriv g x ∧ deriv g x ≤ A * μ := by
    rw [(hg x hx).deriv]
    have hsub : Set.Icc x (x + 1) ⊆ Set.Icc (M : ℝ) ((N : ℝ) + 1) := by
      intro y hy
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h := difference_bounds (deriv f) (u := x) (v := x + 1) (by linarith)
      (fun y hy => hdf y (hsub hy)) (fun y hy => hb y (hsub hy))
    simpa using h
  have hsec {u v : ℝ} (hu : (M : ℝ) ≤ u) (hv : v ≤ N) (huv : u ≤ v) :
      μ * (v - u) ≤ g v - g u ∧ g v - g u ≤ A * μ * (v - u) := by
    apply difference_bounds g huv
    · intro x hx
      exact (hg x ⟨hu.trans hx.1, hx.2.trans hv⟩).differentiableAt
    · intro x hx
      exact hgb x ⟨hu.trans hx.1, hx.2.trans hv⟩
  let a : ℕ → ℝ := fun n => f ((M + n : ℕ) : ℝ)
  let L : ℕ := N - M
  have hinc (n : ℕ) : a (n + 1) - a n = g ((M + n : ℕ) : ℝ) := by
    simp only [a, g, Nat.cast_add, Nat.cast_one, add_assoc]
  have hspace : ∀ i ≤ L, ∀ j ≤ L, i ≤ j →
      μ * ((j : ℝ) - i) ≤ (a (j + 1) - a j) - (a (i + 1) - a i) := by
    intro i hi j hj hij
    have hMi : (M : ℝ) ≤ ((M + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M i
    have hMj : ((M + j : ℕ) : ℝ) ≤ N := by exact_mod_cast (show M + j ≤ N by dsimp [L] at hj; omega)
    have hij' : ((M + i : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast (show M + i ≤ M + j by omega)
    have h := (hsec hMi hMj hij').1
    rw [hinc, hinc]
    convert h using 1
    push_cast
    ring
  have hspan : (a (L + 1) - a L) - (a 1 - a 0) ≤ A * μ * L := by
    have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have h := (hsec (u := M) (v := N) le_rfl le_rfl hMN').2
    have he : M + L = N := by dsimp [L]; omega
    rw [hinc, show a 1 - a 0 = g M by simpa using hinc 0, he]
    convert h using 1
    dsimp [L]
    rw [Nat.cast_sub hMN]
  have ht := discrete_second_derivative a L hμ hA hspace hspan
  have he : (∑ n ∈ Finset.Icc M N, phase (f n)) = ∑ n ∈ Finset.range (L + 1), phase (a n) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hlength : Order.succ N - M = L + 1 := by dsimp [L]; omega
    rw [hlength]
  rw [he]
  convert ht using 1
  dsimp [L]
  rw [Nat.cast_sub hMN]

/-- Negating a real phase conjugates its exponential. -/
theorem phase_neg (u : ℝ) : phase (-u) = starRingEnd ℂ (phase u) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The negative-second-derivative version follows by conjugation. -/
theorem second_derivative_bound_neg (f : ℝ → ℝ) {M N : ℕ} (hMN : M ≤ N) {μ A : ℝ}
    (hμ : 0 < μ) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x)
    (hdf : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1),
      -A * μ ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -μ) :
    ‖∑ n ∈ Finset.Icc M N, phase (f n)‖ ≤
      16 * (A + 1) * (((N : ℝ) - M + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
  have h := second_derivative_bound (fun x => -f x) hMN hμ hA
    (fun x hx => (hf x hx).neg)
    (fun x hx => by simpa only [deriv.fun_neg'] using (hdf x hx).fun_neg)
    (fun x hx => by
      simpa only [deriv.fun_neg', deriv.fun_neg] using
        (show μ ≤ -deriv (deriv f) x ∧ -deriv (deriv f) x ≤ A * μ by
          constructor <;> linarith [hb x hx]))
  simpa only [phase_neg, ← map_sum, Complex.norm_conj] using h

/-- Usual neighborhood formulation of the second-derivative test, with either fixed sign. -/
theorem second_derivative_test (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℝ), 0 < μ → ∀ (M N : ℕ), M ≤ N →
      ∀ (f : ℝ → ℝ) (U : Set ℝ), IsOpen U →
      Set.Icc (M : ℝ) ((N : ℝ) + 1) ⊆ U →
      DifferentiableOn ℝ f U → DifferentiableOn ℝ (deriv f) U →
      ((∀ x ∈ U, μ ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ A * μ) ∨
        (∀ x ∈ U, -A * μ ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -μ)) →
      ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * (f n : ℝ))‖ ≤
        C * (((N : ℝ) - M + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
  refine ⟨16 * (A + 1), by positivity, ?_⟩
  intro μ hμ M N hMN f U hU hsub hf hdf hb
  have hf' : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ f x :=
    fun x hx => hf.differentiableAt (hU.mem_nhds (hsub hx))
  have hdf' : ∀ x ∈ Set.Icc (M : ℝ) ((N : ℝ) + 1), DifferentiableAt ℝ (deriv f) x :=
    fun x hx => hdf.differentiableAt (hU.mem_nhds (hsub hx))
  have ht : ‖∑ n ∈ Finset.Icc M N, phase (f n)‖ ≤
      16 * (A + 1) * (((N : ℝ) - M + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := by
    rcases hb with hb | hb
    · exact second_derivative_bound f hMN hμ hA hf' hdf' (fun x hx => hb x (hsub hx))
    · exact second_derivative_bound_neg f hMN hμ hA hf' hdf' (fun x hx => hb x (hsub hx))
  convert ht using 1
  congr 2
  funext n
  unfold phase
  congr 1
  push_cast
  ring

end DirichletWeylBound.SecondDerivative
