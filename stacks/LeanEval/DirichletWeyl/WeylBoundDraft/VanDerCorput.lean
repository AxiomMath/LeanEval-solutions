module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.VanDerCorput

open Complex
local notation "conj" => starRingEnd ℂ

variable {m : ℕ} [NeZero m]

theorem sum_shift {A : Type*} [AddCommMonoid A] (F : ZMod m → A) (h : ℕ) :
    (∑ x : ZMod m, F (x + h)) = ∑ x : ZMod m, F x :=
  Fintype.sum_equiv (Equiv.addRight (h : ZMod m)) _ _ (fun _ => rfl)

noncomputable def shifts (F : ZMod m → ℂ) (H : ℕ) (x : ZMod m) : ℂ :=
  ∑ h ∈ Finset.range H, F (x + h)
noncomputable def energy (F : ZMod m → ℂ) (H : ℕ) : ℝ :=
  ∑ x : ZMod m, ‖shifts F H x‖ ^ 2
noncomputable def correlation (F : ZMod m → ℂ) (h : ℕ) : ℂ :=
  ∑ x : ZMod m, F (x + h) * conj (F x)
noncomputable def diagonal (F : ZMod m → ℂ) : ℝ :=
  ∑ x : ZMod m, ‖F x‖ ^ 2
noncomputable def correlationMass (F : ZMod m → ℂ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 (H - 1), ‖correlation F h‖

theorem sum_range_reverse_Icc {A : Type*} [AddCommMonoid A] (g : ℕ → A) (H : ℕ) :
    (∑ h ∈ Finset.range H, g (H - h)) = ∑ k ∈ Finset.Icc 1 H, g k := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  calc
    _ = ∑ h ∈ Finset.range H, g ((H - 1 - h) + 1) := by
      apply Finset.sum_congr rfl
      intro h hh
      congr 1
      have := Finset.mem_range.mp hh
      omega
    _ = ∑ h ∈ Finset.range H, g (h + 1) := Finset.sum_range_reflect (fun k => g (k + 1)) H
    _ = _ := by simp [Nat.add_comm]

theorem correlation_translate (F : ZMod m → ℂ) {h H : ℕ} (hh : h ≤ H) :
    (∑ x : ZMod m, F (x + H) * conj (F (x + h))) = correlation F (H - h) := by
  have ha : (H : ZMod m) = (h : ZMod m) + (H - h : ℕ) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hh]
  calc
    _ = ∑ x : ZMod m, F ((x + h) + (H - h : ℕ)) * conj (F (x + h)) := by
      simp only [ha, add_assoc]
    _ = _ := sum_shift (fun x : ZMod m => F (x + ((H - h : ℕ) : ZMod m)) * conj (F x)) h

theorem norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * conj a).re := by
  simp only [Complex.sq_norm, Complex.normSq_add, mul_re, conj_re, conj_im]
  ring

theorem energy_succ (F : ZMod m → ℂ) (H : ℕ) :
    energy F (H + 1) = energy F H + diagonal F +
      2 * ∑ h ∈ Finset.Icc 1 H, (correlation F h).re := by
  have hcross : (∑ x : ZMod m, (F (x + H) * conj (shifts F H x)).re) =
      ∑ h ∈ Finset.Icc 1 H, (correlation F h).re := by
    simp only [shifts, map_sum, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    have he : (∑ h ∈ Finset.range H, ∑ x : ZMod m, (F (x + H) * conj (F (x + h))).re) =
        ∑ h ∈ Finset.range H, (correlation F (H - h)).re := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [← Complex.re_sum, correlation_translate F (Finset.mem_range.mp hh).le]
    rw [he]
    exact sum_range_reverse_Icc (fun k => (correlation F k).re) H
  unfold energy
  simp only [shifts, Finset.sum_range_succ, norm_add_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [sum_shift (fun x => ‖F x‖ ^ 2) H]
  change _ + diagonal F + 2 * (∑ x : ZMod m, (F (x + H) * conj (shifts F H x)).re) = _
  rw [hcross]

theorem energy_le (F : ZMod m → ℂ) (H : ℕ) :
    energy F H ≤ (H : ℝ) * (diagonal F + 2 * correlationMass F H) := by
  induction H with
  | zero => simp [energy, shifts]
  | succ H ih =>
    have hmono : correlationMass F H ≤ correlationMass F (H + 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc le_rfl (by omega)
      · intro h _ _; exact norm_nonneg _
    have hc : (∑ h ∈ Finset.Icc 1 H, (correlation F h).re) ≤ correlationMass F (H + 1) := by
      simp only [correlationMass, Nat.add_sub_cancel]
      exact Finset.sum_le_sum fun h _ => (Complex.re_le_norm (correlation F h))
    rw [energy_succ]
    have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    push_cast
    nlinarith

theorem sum_shifts (F : ZMod m → ℂ) (H : ℕ) :
    (∑ x : ZMod m, shifts F H x) = (H : ℂ) * ∑ x : ZMod m, F x := by
  unfold shifts
  rw [Finset.sum_comm]
  simp only [sum_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem norm_sum_sq_le_card (F : ZMod m → ℂ) :
    ‖∑ x : ZMod m, F x‖ ^ 2 ≤ (m : ℝ) * ∑ x : ZMod m, ‖F x‖ ^ 2 := by
  calc
    _ ≤ (∑ x : ZMod m, ‖F x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card (ZMod m) : ℝ) * ∑ x : ZMod m, ‖F x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [ZMod.card]

theorem cyclic_van_der_corput (F : ZMod m → ℂ) {H : ℕ} (hH : 1 ≤ H) :
    ‖∑ x : ZMod m, F x‖ ^ 2 ≤ (m : ℝ) / H * (diagonal F + 2 * correlationMass F H) := by
  have hHp : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  have hcs := norm_sum_sq_le_card (shifts F H)
  rw [sum_shifts, norm_mul, Complex.norm_natCast, mul_pow] at hcs
  have he := mul_le_mul_of_nonneg_left (energy_le F H) (Nat.cast_nonneg m)
  change _ ≤ (m : ℝ) * energy F H at hcs
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hHp).mpr
  apply (mul_le_mul_iff_right₀ hHp).mp
  nlinarith [hcs.trans he]

theorem sum_zmod_eq_sum_range {A : Type*} [AddCommMonoid A] (g : ZMod m → A) :
    (∑ x : ZMod m, g x) = ∑ n ∈ Finset.range m, g n := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hcast (i : Fin m) : ZMod.finEquiv m i = (i : ℕ) := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact (Fin.cast_val_eq_self i).symm
  have h := ((ZMod.finEquiv m).toEquiv.sum_comp g)
  change (∑ i : Fin m, g (ZMod.finEquiv m i)) = ∑ x : ZMod m, g x at h
  simpa only [hcast] using h.symm

noncomputable def extend (N : ℕ) (f : ℕ → ℂ) (x : ZMod m) : ℂ :=
  if x.val ∈ Finset.Icc 1 N then f x.val else 0

omit [NeZero m] in
theorem extend_nat (N : ℕ) (f : ℕ → ℂ) {n : ℕ} (hn : n < m) :
    extend N f (n : ZMod m) = if n ∈ Finset.Icc 1 N then f n else 0 := by
  simp only [extend, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem sum_extend {A : Type*} [AddCommMonoid A] (g : ℂ → A) (hg : g 0 = 0)
    {N : ℕ} (hN : N < m) (f : ℕ → ℂ) :
    (∑ x : ZMod m, g (extend N f x)) = ∑ n ∈ Finset.Icc 1 N, g (f n) := by
  rw [sum_zmod_eq_sum_range]
  have hsub : Finset.Icc 1 N ⊆ Finset.range m := by
    intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hn).2.trans_lt hN)
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, g (extend N f (n : ZMod m)) := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hn'
      rw [extend_nat N f (Finset.mem_range.mp hn), ite_eq_right hn', hg]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [extend_nat N f (Finset.mem_range.mp (hsub hn)), ite_eq_left hn]

theorem correlation_extend {N h : ℕ} (hbound : N + h < m) (f : ℕ → ℂ) :
    correlation (extend N f : ZMod m → ℂ) h =
      ∑ n ∈ Finset.Icc 1 (N - h), f (n + h) * conj (f n) := by
  unfold correlation
  rw [sum_zmod_eq_sum_range]
  have hN : N < m := (Nat.le_add_right N h).trans_lt hbound
  have hsub : Finset.Icc 1 (N - h) ⊆ Finset.range m := by
    intro n hn
    exact Finset.mem_range.mpr (((Finset.mem_Icc.mp hn).2.trans (Nat.sub_le N h)).trans_lt hN)
  calc
    _ = ∑ n ∈ Finset.Icc 1 (N - h),
        extend N f ((n : ZMod m) + (h : ZMod m)) * conj (extend N f (n : ZMod m)) := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hn'
      have hnm := Finset.mem_range.mp hn
      rw [extend_nat N f hnm]
      by_cases hmem : n ∈ Finset.Icc 1 N
      · rw [ite_eq_left hmem]
        have hnh : n + h < m := (Nat.add_le_add_right (Finset.mem_Icc.mp hmem).2 h).trans_lt hbound
        have hout : n + h ∉ Finset.Icc 1 N := by
          simp only [Finset.mem_Icc] at hmem hn' ⊢
          omega
        rw [← Nat.cast_add, extend_nat N f hnh, ite_eq_right hout, zero_mul]
      · rw [ite_eq_right hmem, map_zero, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hmem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans (Nat.sub_le N h)⟩
      have hmem' : n + h ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      have hnh : n + h < m := (Finset.mem_Icc.mp hmem').2.trans_lt hN
      rw [extend_nat N f (Finset.mem_range.mp (hsub hn)), ite_eq_left hmem,
        ← Nat.cast_add, extend_nat N f hnh, ite_eq_left hmem']

/-- Finite van der Corput differencing, with all boundary terms retained. -/
theorem finite_van_der_corput (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N) (f : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 N, f n‖ ^ 2 ≤
      (2 * (N : ℝ) / (H : ℝ)) * ((∑ n ∈ Finset.Icc 1 N, ‖f n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.Icc 1 (N - h), f (n + h) * conj (f n)‖) := by
  let _ : NeZero (N + H) := ⟨by omega⟩
  have hN : N < N + H := by omega
  have hHp : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  have hb := cyclic_van_der_corput (extend N f : ZMod (N + H) → ℂ) hH
  have hs : (∑ x : ZMod (N + H), extend N f x) = ∑ n ∈ Finset.Icc 1 N, f n :=
    sum_extend id rfl hN f
  have hd : diagonal (extend N f : ZMod (N + H) → ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ‖f n‖ ^ 2 := sum_extend (fun z => ‖z‖ ^ 2) (by simp) hN f
  have hc : correlationMass (extend N f : ZMod (N + H) → ℂ) H =
      ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Icc 1 (N - h), f (n + h) * conj (f n)‖ := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [correlation_extend (by have := (Finset.mem_Icc.mp hh).2; omega)]
  rw [hs, hd, hc] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right
  · apply div_le_div_of_nonneg_right _ hHp.le
    push_cast
    exact_mod_cast (show N + H ≤ 2 * N by omega)
  · positivity

end DirichletWeylBound.VanDerCorput
