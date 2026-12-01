module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

theorem arith_step {Q P S t r m : ℕ} (hr : Q = t + r) (hP : P ≤ Q ^ m)
    (ih : Q ^ (m + 1) ≤ Q * P + Q ^ m * S) :
    Q ^ (m + 1 + 1) ≤ Q * (P * r) + Q ^ (m + 1) * (S + t) := by
  have h2 : Q * Q ^ (m + 1) ≤ Q * (Q * P + Q ^ m * S) := Nat.mul_le_mul_left _ ih
  have h3 : Q * t * P ≤ Q * t * Q ^ m := Nat.mul_le_mul_left _ hP
  have e1 : Q ^ (m + 1 + 1) = Q * Q ^ (m + 1) := by ring
  have e2 : Q ^ (m + 1) = Q * Q ^ m := by ring
  have e3 : Q * (Q * P + Q ^ m * S) = Q * (P * r) + Q * t * P + Q ^ (m + 1) * S := by
    have : Q * P = (t + r) * P := by rw [← hr]
    calc Q * (Q * P + Q ^ m * S) = Q * (Q * P) + Q * Q ^ m * S := by ring
      _ = Q * ((t + r) * P) + Q ^ (m + 1) * S := by rw [this, e2]
      _ = _ := by ring
  have e4 : Q ^ (m + 1) * (S + t) = Q ^ (m + 1) * S + Q * t * Q ^ m := by rw [e2]; ring
  rw [e1, e4]
  calc Q * Q ^ (m + 1) ≤ Q * (Q * P + Q ^ m * S) := h2
    _ = Q * (P * r) + Q * t * P + Q ^ (m + 1) * S := e3
    _ ≤ Q * (P * r) + (Q ^ (m + 1) * S + Q * t * Q ^ m) := by omega

/-- Lower bound `∏_{j<m}(Q − q^j) ≥ Q^m / 2` for `m < n`, `Q = q^n`. -/
theorem prod_sub_ge {q n m : ℕ} (hq : 2 ≤ q) (hmn : m < n) :
    (q ^ n) ^ m ≤ 2 * ∏ j ∈ Finset.range m, (q ^ n - q ^ j) := by
  have hQ : ∀ j, j < n → q ^ j ≤ q ^ n := fun j hj => Nat.pow_le_pow_right (by omega) hj.le
  have key : ∀ m, m ≤ n → (q ^ n) ^ (m + 1) ≤
      q ^ n * ∏ j ∈ Finset.range m, (q ^ n - q ^ j) + (q ^ n) ^ m * ∑ j ∈ Finset.range m, q ^ j := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hle : q ^ m ≤ q ^ n := hQ m (by omega)
      have hP : ∏ j ∈ Finset.range m, (q ^ n - q ^ j) ≤ (q ^ n) ^ m := by
        calc ∏ j ∈ Finset.range m, (q ^ n - q ^ j) ≤ ∏ j ∈ Finset.range m, q ^ n :=
              Finset.prod_le_prod' (fun j _ => Nat.sub_le _ _)
          _ = (q ^ n) ^ m := by simp
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      exact arith_step (by omega) hP ih
  have hk := key m hmn.le
  have hS : ∑ j ∈ Finset.range m, q ^ j < q ^ m :=
    Nat.geomSum_lt hq (fun k hk => Finset.mem_range.mp hk)
  have hqm : 2 * q ^ m ≤ q ^ n := by
    calc 2 * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ hq
      _ = q ^ (m + 1) := by ring
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hmn
  generalize q ^ n = Q at *
  generalize ∏ j ∈ Finset.range m, (Q - q ^ j) = P at *
  generalize ∑ j ∈ Finset.range m, q ^ j = S at *
  have hQpos : 0 < Q := by
    have : 0 < q ^ m := by positivity
    omega
  have h1 : Q ^ m * (2 * S) ≤ Q ^ m * Q := Nat.mul_le_mul_left _ (by omega)
  have h3 : Q * (Q ^ m) ≤ Q * (2 * P) := by
    have : Q ^ (m + 1) = Q * Q ^ m := by ring
    nlinarith [h1, hk, this]
  exact Nat.le_of_mul_le_mul_left h3 hQpos

/-- Auxiliary bound `(a − 1)^m ≤ (q − 1) Q^{m−1}`. -/
theorem aux_pow_le {q n m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hmn : m < n) (ha : 1 ≤ a)
    (ha1 : a ≤ q ^ m) (ha2 : 2 * q * a ≤ q ^ n) :
    (a - 1) ^ m ≤ (q - 1) * (q ^ n) ^ (m - 1) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at *
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hq1 : 1 ≤ q - 1 := by omega
    have hk : 1 ≤ k := by omega
    have hqpos : 0 < q := by omega
    have ham : (a - 1) ^ (m' + 1) ≤ a ^ (m' + 1) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have : k = 1 := by omega
      subst this
      -- 2 a ≤ q^(m'+1)
      have h2a : 2 * a ≤ q ^ (m' + 1) := by
        have : q * (2 * a) ≤ q * q ^ (m' + 1) := by
          calc q * (2 * a) = 2 * q * a := by ring
            _ ≤ q ^ (m' + 1 + 1) := ha2
            _ = q * q ^ (m' + 1) := by ring
        exact Nat.le_of_mul_le_mul_left this hqpos
      have h3 : (2 * a) ^ (m' + 1) ≤ (q ^ (m' + 1)) ^ (m' + 1) := Nat.pow_le_pow_left h2a _
      have e1 : q * (q ^ (m' + 1 + 1)) ^ m' = (q ^ (m' + 1)) ^ (m' + 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ']
        congr 1
        ring
      have h7 : q ≤ 2 ^ (m' + 1) * (q - 1) := by
        have : 2 ≤ 2 ^ (m' + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc q ≤ 2 * (q - 1) := by omega
          _ ≤ 2 ^ (m' + 1) * (q - 1) := Nat.mul_le_mul_right _ this
      have h8 : 2 ^ (m' + 1) * a ^ (m' + 1) ≤ 2 ^ (m' + 1) * ((q - 1) * (q ^ (m' + 1 + 1)) ^ m') := by
        calc 2 ^ (m' + 1) * a ^ (m' + 1) = (2 * a) ^ (m' + 1) := by rw [mul_pow]
          _ ≤ (q ^ (m' + 1)) ^ (m' + 1) := h3
          _ = q * (q ^ (m' + 1 + 1)) ^ m' := e1.symm
          _ ≤ 2 ^ (m' + 1) * (q - 1) * (q ^ (m' + 1 + 1)) ^ m' := Nat.mul_le_mul_right _ h7
          _ = 2 ^ (m' + 1) * ((q - 1) * (q ^ (m' + 1 + 1)) ^ m') := by ring
      have := Nat.le_of_mul_le_mul_left h8 (by positivity)
      calc (a - 1) ^ (m' + 1) ≤ a ^ (m' + 1) := ham
        _ ≤ _ := this
        _ = (q - 1) * (q ^ (m' + 1 + 1)) ^ (m' + 1 - 1) := by simp
    · -- k ≥ 2
      calc (a - 1) ^ (m' + 1) ≤ a ^ (m' + 1) := ham
        _ ≤ (q ^ (m' + 1)) ^ (m' + 1) := Nat.pow_le_pow_left ha1 _
        _ = q ^ ((m' + 1) * (m' + 1)) := by rw [← pow_mul]
        _ ≤ q ^ ((m' + 1 + k) * m') := Nat.pow_le_pow_right hqpos (by nlinarith)
        _ = (q ^ (m' + 1 + k)) ^ m' := by rw [pow_mul]
        _ ≤ (q - 1) * (q ^ (m' + 1 + k)) ^ m' := Nat.le_mul_of_pos_left _ hq1
        _ = (q - 1) * (q ^ (m' + 1 + k)) ^ (m' + 1 - 1) := by simp

/-- Main numeric inequality. -/
theorem num_main {q n m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hmn : m < n) (ha : 1 ≤ a)
    (ha1 : a ≤ q ^ m) (ha2 : 2 * q * a ≤ q ^ n) :
    2 * q * (q ^ n - 1) * (a * (a - 1) ^ m) ≤ (q - 1) * (q ^ n) ^ (m + 1) := by
  have h1 := aux_pow_le hq hm hmn ha ha1 ha2
  set Q := q ^ n
  have hQ1 : Q - 1 ≤ Q := Nat.sub_le _ _
  have hpow : (Q) ^ (m + 1) = Q * Q * Q ^ (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  calc 2 * q * (Q - 1) * (a * (a - 1) ^ m) = (Q - 1) * ((2 * q * a) * (a - 1) ^ m) := by ring
    _ ≤ Q * (Q * ((q - 1) * Q ^ (m - 1))) := by
        apply Nat.mul_le_mul hQ1
        exact Nat.mul_le_mul ha2 h1
    _ = (q - 1) * Q ^ (m + 1) := by rw [hpow]; ring

end CFSG.Applications.LeanEval.FiveTransitive.Patton
