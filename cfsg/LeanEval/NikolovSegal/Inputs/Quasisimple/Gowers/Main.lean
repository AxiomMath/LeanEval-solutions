module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Gowers.Count

/-!
# Gowers.Main

Positivity of the iterated convolution `hseq` for `0/1`-valued functions of large density in
a quasirandom group (Gowers' trick, Nikolov–Segal, Annals 2007, §2).
-/

public section

namespace NikolovSegal.KeyThm.Gowers

open Finset

variable {G : Type*} [Group G] [Fintype G] {a : ℕ → G → ℝ}

theorem exists_of_hseq_ne (k : ℕ) (g : G) (h : hseq a k g ≠ 0) :
    ∃ x : Fin (k + 1) → G, (∀ i : Fin (k + 1), a i (x i) ≠ 0) ∧ prodFin x = g := by
  induction k generalizing g with
  | zero =>
    refine ⟨fun _ => g, fun i => ?_, by simp [prodFin]⟩
    have : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
    subst this
    simpa [hseq] using h
  | succ k ih =>
    simp only [hseq, cv] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : hseq a k (g * z⁻¹) ≠ 0 := left_ne_zero_of_mul hz
    have h2 : a (k + 1) z ≠ 0 := right_ne_zero_of_mul hz
    obtain ⟨y, hy, hp⟩ := ih (g * z⁻¹) h1
    refine ⟨Fin.snoc y z, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h2
      · simpa using hy j
    · show (List.ofFn (Fin.snoc y z : Fin (k + 2) → G)).prod = g
      rw [List.ofFn_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.prod_append,
        List.prod_singleton]
      have : (List.ofFn y).prod = g * z⁻¹ := hp
      have e : (List.ofFn fun i : Fin (k + 1) => (Fin.snoc y z : Fin (k + 2) → G) i.castSucc) =
                                                   List.ofFn y := by
        congr 1; funext i; simp
      have e2 : (List.ofFn fun i => y i) = List.ofFn y := rfl
      rw [e2, this]; simp

theorem hseq_pos (m : ℕ) (hq : IsQuasirandom G m) (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ)
    (hP : (Fintype.card G : ℝ) ^ (k + 2) < Pr a (k + 1) * (m : ℝ) ^ k) (g : G) :
    0 < hseq a (k + 1) g := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < Pr a (k + 1) * (m : ℝ) ^ k := lt_trans (by positivity) hP
  have hPnn : 0 ≤ Pr a (k + 1) := by
    induction k with
    | zero => simp only [Pr]; exact Finset.prod_nonneg fun i _ => sz_nonneg ha i
    | succ k _ => simp only [Pr]; exact Finset.prod_nonneg fun i _ => sz_nonneg ha i
  have hP0 : 0 < Pr a (k + 1) := by
    rcases hPnn.eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hmk : 0 < (m : ℝ) ^ k := by
    rcases (by positivity : (0:ℝ) ≤ (m:ℝ) ^ k).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have h1 := dev_sq_le ha k g
  have h2 := dv_bound m hq ha k
  have hs := sz_nonneg ha (k + 1)
  set dev := hseq a (k + 1) g - Pr a (k + 1) / Fintype.card G with hdev
  set c := Pr a (k + 1) / (Fintype.card G : ℝ) with hc
  have h3 : (m : ℝ) ^ k * dev ^ 2 ≤ (Fintype.card G : ℝ) ^ k * Pr a (k + 1) := by
    calc (m : ℝ) ^ k * dev ^ 2 ≤ (m : ℝ) ^ k * (Dv a k * sz a (k + 1)) := by gcongr
      _ = ((m : ℝ) ^ k * Dv a k) * sz a (k + 1) := by ring
      _ ≤ ((Fintype.card G : ℝ) ^ k * Pr a k) * sz a (k + 1) := by gcongr
      _ = _ := by rw [Pr_succ]; ring
  have h4 : (Fintype.card G : ℝ) ^ k * Pr a (k + 1) < (m : ℝ) ^ k * c ^ 2 := by
    rw [hc, div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    calc (Fintype.card G : ℝ) ^ k * Pr a (k + 1) * (Fintype.card G : ℝ) ^ 2
        = (Fintype.card G : ℝ) ^ (k + 2) * Pr a (k + 1) := by ring
      _ < (Pr a (k + 1) * (m : ℝ) ^ k) * Pr a (k + 1) := by gcongr
      _ = _ := by ring
  have h5 : dev ^ 2 < c ^ 2 := by
    have := lt_of_le_of_lt h3 h4
    exact lt_of_mul_lt_mul_left this hmk.le
  have hc0 : 0 ≤ c := by positivity
  have := abs_lt.mp (abs_lt_of_sq_lt_sq h5 hc0)
  linarith [this.1]

end NikolovSegal.KeyThm.Gowers
