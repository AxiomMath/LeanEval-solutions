module

public import Mathlib

/-!
# Auxiliary facts for `FamilyOmegaLarge`: arithmetic and generic simple-group lemmas

`BLUEPRINT-MSForms.md` §4.  Elementary inequalities used to compare the order formulas of `PΩ`
(products `∏ (q^(2i) - 1)`, powers of `q`, factorials) with `q^(2 dim)` and `dim!`, together with
the generic lemma `simple_not_comm_of_dvd` (a finite simple group with a prime divisor `p < |G|` of its
order is nonabelian).

**References.** Order formulas: Kleidman–Liebeck Table 2.1.C; Nikolov–Segal, Ann. Math. 165 (2007), the `LargeSimple` hypothesis of the scheme count.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

/-! ### Generic finite simple groups -/

/-- A finite simple group whose order is divisible by a prime `p < |G|` is nonabelian. -/
theorem simple_not_comm_of_dvd {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Nat.card G) (hlt : p < Nat.card G) : ¬ IsMulCommutative G := by
  intro hc
  have hpr : (Nat.card G).Prime := Group.is_simple_iff_prime_card.1 ‹_›
  have := (Nat.prime_dvd_prime_iff_eq hp hpr).1 hd
  omega

/-! ### Arithmetic -/

/-- Lower bound `q ^ (n * n) ≤ ∏_{i=1}^n (q ^ (2 i) - 1)` for `q ≥ 2`. -/
theorem prod_sq_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    q ^ (n * n) ≤ ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h1 : q ^ (2 * (k + 1) - 1) ≤ q ^ (2 * (k + 1)) - 1 := by
      have : q ^ (2 * (k + 1)) = q * q ^ (2 * (k + 1) - 1) := by
        rw [← pow_succ']; congr 1 <;> omega
      have h0 : 0 < q ^ (2 * (k + 1) - 1) := by positivity
      have : q ^ (2 * (k + 1) - 1) + 1 ≤ q * q ^ (2 * (k + 1) - 1) := by nlinarith
      omega
    calc q ^ ((k + 1) * (k + 1)) = q ^ (k * k) * q ^ (2 * (k + 1) - 1) := by
          rw [← pow_add]; congr 1
          rcases k with _ | k
          · simp
          · simp only [Nat.mul_add, Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul ih h1

/-- For `q ≥ 2` and `n ≥ 1`, `q ^ (n - 1) ≤ q ^ n - 1`. -/
theorem pred_pow_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 1 ≤ n) : q ^ (n - 1) ≤ q ^ n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h0 : 0 < q ^ m := by positivity
  rw [pow_succ]
  have : q ^ m + 1 ≤ q ^ m * q := by nlinarith
  omega

/-- For `q ≥ 2` and `n ≥ 1`, `q ^ (n - 1) ≤ q ^ n + 1`. -/
theorem pred_pow_le' (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 1 ≤ n) : q ^ (n - 1) ≤ q ^ n + 1 := by
  have := pred_pow_le q hq n hn
  omega

/-- Lower bound for the order numerator of `Ω^±_{2n}`. -/
theorem omegaPM_num_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : q ^ (n - 1) ≤ t) :
    q ^ (2 * n * (n - 1)) ≤
      q ^ (n * (n - 1)) * t * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1) := by
  calc q ^ (2 * n * (n - 1)) = q ^ (n * (n - 1)) * q ^ (n - 1) * q ^ ((n - 1) * (n - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) (prod_sq_le q hq _)

/-- Lower bound for the order numerator of `Ω_{2n+1}`. -/
theorem omegaOdd_num_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    q ^ (2 * (n * n)) ≤ q ^ (n * n) * ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul_left _ (prod_sq_le q hq n)

/-- Inductive step for factorial bounds: `(2n+2)(2n+1) ≤ 2 ^ (4n)` for `n ≥ 1`. -/
theorem step_aux (n : ℕ) (hn : 1 ≤ n) : (2 * n + 2) * (2 * n + 1) ≤ 2 ^ (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by rw [mul_add, pow_add]; norm_num; ring
    rw [this]; nlinarith

/-- Inductive step for factorial bounds: `(2n+3)(2n+2) ≤ 2 ^ (4n+2)` for `n ≥ 1`. -/
theorem step_aux' (n : ℕ) (hn : 1 ≤ n) : (2 * n + 3) * (2 * n + 2) ≤ 2 ^ (4 * n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (4 * (k + 1) + 2) = 16 * 2 ^ (4 * k + 2) := by
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by ring, pow_add]; norm_num; ring
    rw [this]; nlinarith

/-- `(2n)!` is small compared to `2^(2n(n-1))`. -/
theorem factorial_two_mul_le (n : ℕ) (hn : 4 ≤ n) :
    8 * (2 * n).factorial ≤ 2 ^ (2 * n * (n - 1)) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    have hf : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [e, Nat.factorial_succ, show 2 * k + 1 = (2 * k).succ from rfl, Nat.factorial_succ]
    have hp : 2 ^ (2 * (k + 1) * (k + 1 - 1)) = 2 ^ (2 * k * (k - 1)) * 2 ^ (4 * k) := by
      rw [← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [hf, hp]
    have hs := step_aux k (by omega)
    calc 8 * ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial))
        = ((2 * k + 2) * (2 * k + 1)) * (8 * (2 * k).factorial) := by ring
      _ ≤ 2 ^ (4 * k) * 2 ^ (2 * k * (k - 1)) := Nat.mul_le_mul hs ih
      _ = _ := by ring

/-- `(2n+1)!` is small compared to `2^(2n²)`. -/
theorem factorial_odd_le (n : ℕ) (hn : 3 ≤ n) :
    8 * (2 * n + 1).factorial ≤ 2 ^ (2 * (n * n)) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hf : (2 * (k + 1) + 1).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2).succ from rfl, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1).succ from rfl, Nat.factorial_succ]
    have hp : 2 ^ (2 * ((k + 1) * (k + 1))) = 2 ^ (2 * (k * k)) * 2 ^ (4 * k + 2) := by
      rw [← pow_add]; congr 1; ring
    rw [hf, hp]
    have hs := step_aux' k (by omega)
    calc 8 * ((2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial))
        = ((2 * k + 3) * (2 * k + 2)) * (8 * (2 * k + 1).factorial) := by ring
      _ ≤ 2 ^ (4 * k + 2) * 2 ^ (2 * (k * k)) := Nat.mul_le_mul hs ih
      _ = _ := by ring

/-- `4 (T + 1) ≤ q^(2n(n-1))` for `T = max (q^(4n)) ((2n)!)`-type targets, `n ≥ 4`. -/
theorem pm_target_le (q n : ℕ) (hq : 2 ≤ q) (hn : 4 ≤ n) :
    4 * (q ^ (4 * n) + 1) ≤ q ^ (2 * n * (n - 1)) ∧
    4 * ((2 * n).factorial + 1) ≤ q ^ (2 * n * (n - 1)) := by
  have hY : 2 ^ (2 * n * (n - 1)) ≤ q ^ (2 * n * (n - 1)) := Nat.pow_le_pow_left hq _
  have hf := factorial_two_mul_le n hn
  have h8 : 8 ≤ 2 ^ (2 * n * (n - 1)) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          rw [show m + 4 - 1 = m + 3 by omega]; nlinarith)
  constructor
  · have e : q ^ (2 * n * (n - 1)) = q ^ (4 * n + 3) * q ^ (2 * n * (n - 1) - (4 * n + 3)) := by
      rw [← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [show m + 4 - 1 = m + 3 by omega]
      zify [show 4 * (m + 4) + 3 ≤ 2 * (m + 4) * (m + 3) by nlinarith]
      ring
    have h1 : 1 ≤ q ^ (2 * n * (n - 1) - (4 * n + 3)) := Nat.one_le_pow _ _ (by omega)
    have h2 : 8 ≤ q ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left hq 3
    have h3 : 1 ≤ q ^ (4 * n) := Nat.one_le_pow _ _ (by omega)
    rw [e, pow_add]
    nlinarith [Nat.mul_le_mul h2 h1]
  · omega

/-- Numerical target for type `B_n` (`n ≥ 3`): both `4 (q^(2(2n+1)) + 1)` and `4 ((2n+1)! + 1)` are at most `q ^ (2 n²)`. -/
theorem odd_target_le (q n : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) :
    4 * (q ^ (2 * (2 * n + 1)) + 1) ≤ q ^ (2 * (n * n)) ∧
    4 * ((2 * n + 1).factorial + 1) ≤ q ^ (2 * (n * n)) := by
  have hY : 2 ^ (2 * (n * n)) ≤ q ^ (2 * (n * n)) := Nat.pow_le_pow_left hq _
  have hf := factorial_odd_le n hn
  have hfpos := Nat.factorial_pos (2 * n + 1)
  constructor
  · have e : q ^ (2 * (n * n)) = q ^ (2 * (2 * n + 1) + 3) * q ^ (2 * (n * n) - (2 * (2 * n + 1) + 3)) := by
      rw [← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      zify [show 2 * (2 * (m + 3) + 1) + 3 ≤ 2 * ((m + 3) * (m + 3)) by nlinarith]
      ring
    have h1 : 1 ≤ q ^ (2 * (n * n) - (2 * (2 * n + 1) + 3)) := Nat.one_le_pow _ _ (by omega)
    have h2 : 8 ≤ q ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left hq 3
    have h3 : 1 ≤ q ^ (2 * (2 * n + 1)) := Nat.one_le_pow _ _ (by omega)
    rw [e, pow_add]
    nlinarith [Nat.mul_le_mul h2 h1]
  · omega

end NikolovSegal.MS.Forms
