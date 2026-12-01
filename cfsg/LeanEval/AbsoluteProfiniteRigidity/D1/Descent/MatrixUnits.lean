module
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.StructureConstants

/-!
# F56, matrix units: from a nilpotent `n` and `m` with `n m + m n = z n + 1` to `2×2` matrix units

Blueprint node D1.c (Example 4.12), matrix-unit helper for the splitting argument. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `mu`, `mu_mul`, `mu_indep`.
-/

@[expose] public section
set_option autoImplicit false
namespace AbsoluteProfiniteRigidity.Submission.D1
open Matrix

section MU
variable {F : Type*} [Field F] {R : Type*} [Ring R] [Algebra F R]

/-- Matrix units built from a nilpotent `n` and `m` with `n m + m n = z n + 1`:
`e 0 0 = n m`, `e 0 1 = n`, `e 1 0 = (1 - n m) m (n m)`, `e 1 1 = 1 - n m`. -/
def mu (n m : R) : Fin 2 → Fin 2 → R
  | 0, 0 => n * m
  | 0, 1 => n
  | 1, 0 => (1 - n * m) * m * (n * m)
  | 1, 1 => 1 - n * m

/-- Multiplication table of the matrix units `mu n m`: `e_ab e_cd = δ_bc e_ad`. -/
theorem mu_mul (n m : R) (z : F) (h0 : n * n = 0) (hH : n * m + m * n = z • n + 1)
    (a b c d : Fin 2) : mu n m a b * mu n m c d = if b = c then mu n m a d else 0 := by
  have hnmn : n * m * n = n := by
    have : n * (n * m + m * n) = n * (z • n + 1) := by rw [hH]
    simp only [mul_add, ← mul_assoc, h0, zero_mul, zero_add, mul_smul_comm, mul_one] at this
    simpa [h0] using this
  have hmn' : m * n = z • n + 1 - n * m := by rw [← hH]; abel
  suffices key : ∀ p : R, n * m = p → p * n = n → m * n = z • n + 1 - p →
      (p * p = p ∧ p * n = n ∧ p * ((1 - p) * m * p) = 0 ∧ p * (1 - p) = 0 ∧ n * p = 0 ∧
        n * n = 0 ∧ n * ((1 - p) * m * p) = p ∧ n * (1 - p) = n ∧
        (1 - p) * m * p * p = (1 - p) * m * p ∧ (1 - p) * m * p * n = 1 - p ∧
        (1 - p) * m * p * ((1 - p) * m * p) = 0 ∧ (1 - p) * m * p * (1 - p) = 0 ∧
        (1 - p) * p = 0 ∧ (1 - p) * n = 0 ∧ (1 - p) * ((1 - p) * m * p) = (1 - p) * m * p ∧
        (1 - p) * (1 - p) = 1 - p) by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ :=
      key (n * m) rfl hnmn hmn'
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp only [mu, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> simp <;>
      first | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 |
        exact f8 | exact f9 | exact f10 | exact f11 | exact f12 | exact f13 | exact f14 |
        exact f15 | exact f16
  intro p hp hpn hmn
  have hpp : p * p = p := by
    calc p * p = p * (n * m) := by rw [hp]
      _ = (p * n) * m := (mul_assoc _ _ _).symm
      _ = p := by rw [hpn, hp]
  have hnp : n * p = 0 := by rw [← hp, ← mul_assoc, h0, zero_mul]
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h2, sub_zero]
  have h4 : n * (1 - p) = n := by rw [mul_sub, mul_one, hnp, sub_zero]
  have h5 : (1 - p) * n = 0 := by rw [sub_mul, one_mul, hpn, sub_self]
  refine ⟨hpp, hpn, ?_, h1, hnp, h0, ?_, h4, ?_, ?_, ?_, ?_, h2, h5, ?_, h3⟩
  · rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, h4, hp, hpp]
  · rw [mul_assoc _ p p, hpp]
  · rw [mul_assoc ((1 - p) * m) p n, hpn, mul_assoc, hmn]
    simp only [mul_sub, mul_add, mul_smul_comm, h5, h2, smul_zero, mul_one]
    abel
  · have : (1 - p) * m * p * (1 - p) = 0 := by rw [mul_assoc ((1 - p) * m) p, h1, mul_zero]
    rw [← mul_assoc ((1 - p) * m * p) ((1 - p) * m) p, ← mul_assoc ((1 - p) * m * p) (1 - p) m, this, zero_mul, zero_mul]
  · rw [mul_assoc ((1 - p) * m) p, h1, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, h3]

/-- The matrix units `mu n m` are linearly independent over `F` when `n ≠ 0`. -/
theorem mu_indep (n m : R) (z : F) (h0 : n * n = 0) (hH : n * m + m * n = z • n + 1)
    (hn : n ≠ 0) (c : Fin 2 → Fin 2 → F) (hc : ∑ a, ∑ b, c a b • mu n m a b = 0) (a b : Fin 2) :
    c a b = 0 := by
  have he : mu n m 0 0 ≠ 0 := by
    intro h
    apply hn
    have := mu_mul n m z h0 hH 0 0 0 1
    rw [h, zero_mul, if_pos rfl] at this
    exact this.symm
  have key : mu n m 0 a * (∑ a', ∑ b', c a' b' • mu n m a' b') * mu n m b 0 = c a b • mu n m 0 0 := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [mu_mul n m z h0 hH]
    · intro b' _ hb'
      simp [mu_mul n m z h0 hH, hb']
    · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [mu_mul n m z h0 hH, ha', Ne.symm ha']
    · simp
  rw [hc, mul_zero, zero_mul] at key
  exact (smul_eq_zero.1 key.symm).resolve_right he

end MU
end AbsoluteProfiniteRigidity.Submission.D1
