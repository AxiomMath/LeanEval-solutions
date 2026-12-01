module

public import LeanEval.Ore.Lie.GLFactor.Statements
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Triangular matrices with `d_i d_j ≠ 1` (all `i, j`) are Siegel-regular
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem key_lt (i a j b : Fin n) (hia : i ≤ a) (hjb : j ≤ b) (hne : (i, j) ≠ (a, b)) :
    (i : ℕ) * n + j < (a : ℕ) * n + b := by
  have hia' : (i : ℕ) ≤ a := hia
  have hjb' : (j : ℕ) ≤ b := hjb
  have hjn := j.isLt
  rcases Nat.lt_or_ge (i : ℕ) a with h | h
  · have : (i : ℕ) * n + n ≤ a * n := by nlinarith
    omega
  · have hia2 : (i : ℕ) = a := le_antisymm hia' h
    have : (j : ℕ) < b := by
      rcases Nat.lt_or_ge (j : ℕ) b with h' | h'
      · exact h'
      · exfalso; apply hne; ext <;> simp <;> omega
    rw [hia2]; omega

theorem siegel_of_lower (s : Matrix (Fin n) (Fin n) K) (hs : ∀ i j : Fin n, i < j → s i j = 0)
    (hd : ∀ i j, s i i * s j j ≠ 1) : GLF.SiegelRegular s := by
  classical
  intro B _ hfix
  by_contra hB
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n => B p.1 p.2 ≠ 0)).Nonempty := by
    obtain ⟨i, j, h⟩ : ∃ i j, B i j ≠ 0 := by
      by_contra h; push Not at h; exact hB (by ext i j; simpa using h i j)
    exact ⟨(i, j), by simpa using h⟩
  obtain ⟨⟨a, b⟩, hp, hmin⟩ := Finset.exists_min_image _
    (fun p : Fin n × Fin n => (p.1 : ℕ) * n + (p.2 : ℕ)) hne
  have hab : B a b ≠ 0 := (Finset.mem_filter.1 hp).2
  have hterm : ∀ i j, (i, j) ≠ (a, b) → s a i * B i j * s b j = 0 := by
    intro i j hij
    by_cases hB0 : B i j = 0
    · simp [hB0]
    have hm := hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB0⟩)
    simp only at hm
    by_cases hia : i ≤ a
    · by_cases hjb : j ≤ b
      · have := key_lt i a j b hia hjb hij
        omega
      · rw [hs b j (not_le.1 hjb)]; simp
    · rw [hs a i (not_le.1 hia)]; simp
  have h1 := congrFun (congrFun hfix a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h1
  rw [Finset.sum_eq_single b] at h1
  · rw [Finset.sum_eq_single a] at h1
    · apply hd a b
      have : B a b * (s a a * s b b - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hab
      · exact sub_eq_zero.1 h
    · intro i _ hi; exact hterm i b (fun h => hi (by simpa using congrArg Prod.fst h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    exact Finset.sum_eq_zero fun i _ => hterm i j (fun h => hj (by simpa using congrArg Prod.snd h))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem siegel_of_upper (s : Matrix (Fin n) (Fin n) K) (hs : ∀ i j : Fin n, j < i → s i j = 0)
    (hd : ∀ i j, s i i * s j j ≠ 1) : GLF.SiegelRegular s := by
  classical
  intro B _ hfix
  by_contra hB
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n => B p.1 p.2 ≠ 0)).Nonempty := by
    obtain ⟨i, j, h⟩ : ∃ i j, B i j ≠ 0 := by
      by_contra h; push Not at h; exact hB (by ext i j; simpa using h i j)
    exact ⟨(i, j), by simpa using h⟩
  obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin n × Fin n => (p.1 : ℕ) * n + (p.2 : ℕ)) hne
  have hab : B a b ≠ 0 := (Finset.mem_filter.1 hp).2
  have hterm : ∀ i j, (i, j) ≠ (a, b) → s a i * B i j * s b j = 0 := by
    intro i j hij
    by_cases hB0 : B i j = 0
    · simp [hB0]
    have hm := hmax (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB0⟩)
    simp only at hm
    by_cases hia : a ≤ i
    · by_cases hjb : b ≤ j
      · have := key_lt a i b j hia hjb (fun h => hij h.symm)
        omega
      · rw [hs b j (not_le.1 hjb)]; simp
    · rw [hs a i (not_le.1 hia)]; simp
  have h1 := congrFun (congrFun hfix a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h1
  rw [Finset.sum_eq_single b] at h1
  · rw [Finset.sum_eq_single a] at h1
    · apply hd a b
      have : B a b * (s a a * s b b - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hab
      · exact sub_eq_zero.1 h
    · intro i _ hi; exact hterm i b (fun h => hi (by simpa using congrArg Prod.fst h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    exact Finset.sum_eq_zero fun i _ => hterm i j (fun h => hj (by simpa using congrArg Prod.snd h))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Siegel regularity is invariant under conjugation. -/
theorem siegel_conj {s P Pi : Matrix (Fin n) (Fin n) K} (h1 : Pi * P = 1) (h2 : P * Pi = 1)
    (hs : GLF.SiegelRegular s) : GLF.SiegelRegular (P * s * Pi) := by
  intro B hB hfix
  have e1 : Piᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have e2 : Pᵀ * Piᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hfix' : P * s * Pi * B * (Piᵀ * sᵀ * Pᵀ) = B := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hfix
  set B' := Pi * B * Piᵀ with hB'
  have hsym : B'ᵀ = B' := by
    rw [hB', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB,
      Matrix.mul_assoc]
  have hkey : s * B' * sᵀ = B' := by
    calc s * B' * sᵀ = Pi * (P * s * Pi * B * (Piᵀ * sᵀ * Pᵀ)) * Piᵀ := by
          simp only [hB', Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Pi P, h1, Matrix.one_mul]
          rw [e2, Matrix.mul_one]
      _ = B' := by rw [hfix']
  have h0 := hs B' hsym hkey
  calc B = P * B' * Pᵀ := by
        simp only [hB', Matrix.mul_assoc]
        rw [e1, Matrix.mul_one, ← Matrix.mul_assoc P Pi, h2, Matrix.one_mul]
    _ = 0 := by rw [h0]; simp

end CFSG.LeanEval.Ore
