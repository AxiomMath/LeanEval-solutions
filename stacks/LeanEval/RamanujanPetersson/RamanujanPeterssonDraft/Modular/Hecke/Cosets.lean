module

public import Mathlib.NumberTheory.Modular

set_option maxSynthPendingDepth 3

/-!
# Hermite normal form for integer matrices of determinant `m`

Every integer matrix of determinant `m ≥ 1` is `SL₂(ℤ)`-equivalent on the left to a unique
`[[a, b], [0, d]]` with `ad = m`, `0 ≤ b < d`.
-/

@[expose] public section

namespace RamanujanPetersson

open scoped MatrixGroups

/-- Existence of the Hermite normal form. -/
theorem exists_hnf (m : ℕ) (hm : 1 ≤ m) (n00 n01 n10 n11 : ℤ)
    (hdet : n00 * n11 - n01 * n10 = m) :
    ∃ (ε : SL(2, ℤ)) (a b : ℕ), a ∣ m ∧ b < m / a ∧
      (ε : Matrix (Fin 2) (Fin 2) ℤ) * !![n00, n01; n10, n11] =
        !![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] := by
  set g : ℕ := Int.gcd n00 n10 with hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Int.gcd_eq_zero_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    rw [h1, h2] at hdet
    simp at hdet
    omega
  have hgpos : (0 : ℤ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  obtain ⟨u, hu⟩ : (g : ℤ) ∣ n00 := Int.gcd_dvd_left n00 n10
  obtain ⟨v, hv⟩ : (g : ℤ) ∣ n10 := Int.gcd_dvd_right n00 n10
  have hbez := Int.gcd_eq_gcd_ab n00 n10
  rw [← hg] at hbez
  set x := Int.gcdA n00 n10
  set y := Int.gcdB n00 n10
  have h1 : u * x + v * y = 1 := by
    have : (g : ℤ) * (u * x + v * y) = (g : ℤ) * 1 := by
      rw [mul_one]; calc (g : ℤ) * (u * x + v * y) = (g * u) * x + (g * v) * y := by ring
        _ = n00 * x + n10 * y := by rw [← hu, ← hv]
        _ = g := hbez.symm
    exact mul_left_cancel₀ hgpos.ne' this
  set b0 := x * n01 + y * n11 with hb0
  set d0 := -v * n01 + u * n11 with hd0
  have hgd : (g : ℤ) * d0 = m := by
    rw [← hdet, hd0, hu, hv]; ring
  have hd0pos : 0 < d0 := by
    by_contra hneg
    push Not at hneg
    have : (g : ℤ) * d0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgpos.le hneg
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    omega
  set q := b0 / d0 with hq
  have hdm : ((m / g : ℕ) : ℤ) = d0 := by
    have : (m : ℤ) = g * d0 := hgd.symm
    have h2 : m = g * d0.toNat := by
      have : ((g * d0.toNat : ℕ) : ℤ) = m := by push_cast; rw [Int.toNat_of_nonneg hd0pos.le]; exact hgd
      exact_mod_cast this.symm
    rw [h2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg0), Int.toNat_of_nonneg hd0pos.le]
  have hbnn : 0 ≤ b0 % d0 := Int.emod_nonneg _ hd0pos.ne'
  have hblt : b0 % d0 < d0 := Int.emod_lt_of_pos _ hd0pos
  have hr : (((b0 % d0).toNat : ℕ) : ℤ) = b0 % d0 := Int.toNat_of_nonneg hbnn
  refine ⟨⟨!![x + q * v, y - q * u; -v, u], ?_⟩, g, (b0 % d0).toNat, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination h1
  · exact Int.natCast_dvd_natCast.mp ⟨d0, hgd.symm⟩
  · have : ((b0 % d0).toNat : ℤ) < ((m / g : ℕ) : ℤ) := by rw [hr, hdm]; exact hblt
    exact_mod_cast this
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hdm]
    all_goals first
      | (rw [hd0]; ring1)
      | (rw [hu, hv]; linear_combination (g : ℤ) * h1)
      | (rw [hu, hv]; ring1)
      | (have : b0 % d0 = b0 - d0 * q := Int.emod_def b0 d0
         rw [this, hb0, hd0]; ring1)

/-- Uniqueness of the Hermite normal form. -/
theorem hnf_unique (a b d a' b' d' : ℤ) (ha : 0 < a) (ha' : 0 < a') (hd : 0 < d) (hd' : 0 < d')
    (hb : 0 ≤ b) (hbd : b < d) (hb' : 0 ≤ b') (hbd' : b' < d') (ε : SL(2, ℤ))
    (h : (ε : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] = !![a', b'; 0, d']) :
    a = a' ∧ b = b' ∧ d = d' := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have hdet := ε.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = r at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s at *
  have hr : r = 0 := by
    rcases h10 with h | h
    · exact h
    · omega
  subst hr
  have hps : p * s = 1 := by linarith
  have hp : p = 1 := by
    have hp0 : 0 < p := by
      by_contra hn
      push Not at hn
      nlinarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with h | h
    · exact h
    · omega
  subst hp
  have hs : s = 1 := by linarith
  subst hs
  have hq : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hl | hl <;> nlinarith
  subst hq
  refine ⟨by linarith, by linarith, by linarith⟩

end RamanujanPetersson
