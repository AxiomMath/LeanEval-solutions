module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Avoid
public import CFSG.LieType.Ree.LargeReeB2FixedCoordinates
public import Mathlib.Algebra.CharP.Basic

/-!
# `ree4_h2` P6′: avoiding the zero set of the coordinate-0 polynomial of the `Y_S`-step

`a₀ + a₃ t + a₅ (t σt + v) + a₉ (t² σt + t v + σ v)` as a polynomial in `(t, v)` is nonzero as soon as one of
`a₃, a₅, a₉` is nonzero, so it has a non-root `(t, v)` different from any prescribed point.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K]

theorem ree4_exists_tv (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) (a0 a3 a5 a9 : K)
    (h : a3 ≠ 0 ∨ a5 ≠ 0 ∨ a9 ≠ 0) (p₀ : K × K) :
    ∃ t v : K, (t, v) ≠ p₀ ∧
      a0 + a3 * t + a5 * (t * largeReeSigma m t + v) +
        a9 * (t ^ 2 * largeReeSigma m t + t * v + largeReeSigma m v) ≠ 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ (m + 1) := ⟨_, rfl⟩
  have hN8 : 8 ≤ N := by
    rw [hN]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let P : (Polynomial K)[X] :=
    C (C a0 + C a3 * X + C a5 * X ^ (N + 1) + C a9 * X ^ (N + 2)) + C (C a5 + C a9 * X) * X +
      C (C a9) * X ^ N
  have hcoef : ∀ i, P.coeff i = (if i = 0 then C a0 + C a3 * X + C a5 * X ^ (N + 1) + C a9 * X ^ (N + 2) else 0) +
      (if i = 1 then C a5 + C a9 * X else 0) + (if i = N then C a9 else 0) := by
    intro i
    simp only [P, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X]
    by_cases h0 : i = 0
    · subst h0
      have : (0 : ℕ) ≠ N := by omega
      simp [this]
    · by_cases h1 : i = 1
      · subst h1
        have : (1 : ℕ) ≠ N := by omega
        simp [this]
      · have h1' : (1 : ℕ) ≠ i := fun e => h1 e.symm
        have h0' : (0 : ℕ) ≠ i := fun e => h0 e.symm
        simp [h0, h1, h1', h0']
  have hNne0 : N ≠ 0 := by omega
  have hNne1 : N ≠ 1 := by omega
  have hP0 : P ≠ 0 := by
    intro h0
    have key : ∀ i, P.coeff i = 0 := fun i => by rw [h0]; simp
    have k0 := key 0
    have k1 := key 1
    have kN := key N
    rw [hcoef] at k0 k1 kN
    simp [hNne0.symm, hNne1.symm, hNne0, hNne1] at k0 k1 kN
    have e3 : a3 = 0 := by
      have := congrArg (fun q : K[X] => q.coeff 1) k0
      simp [coeff_X, coeff_X_pow, coeff_C, show N + 1 ≠ 1 by omega, show N + 2 ≠ 1 by omega, hNne0] at this
      exact this
    have e5 : a5 = 0 := by
      have := congrArg (fun q : K[X] => q.coeff 0) k1
      simpa [coeff_X, coeff_C] using this
    have e9 : a9 = 0 := kN
    rcases h with h3 | h5 | h9
    · exact h3 e3
    · exact h5 e5
    · exact h9 e9
  have hdeg2 : P.natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hcoef]
    have n0 : i ≠ 0 := by omega
    have n1 : i ≠ 1 := by omega
    have nN : i ≠ N := by omega
    simp [n0, n1, nN]
  have hdeg1 : ∀ i, (P.coeff i).natDegree ≤ N + 2 := by
    intro i
    rw [hcoef]
    by_cases h0 : i = 0
    · subst h0
      simp [hNne0.symm, hNne0]
      compute_degree
    · by_cases h1 : i = 1
      · subst h1
        simp [hNne1.symm, hNne1]
        compute_degree
        omega
      · by_cases hN' : i = N
        · subst hN'
          simp [h0, h1]
        · simp [h0, h1, hN']
  have hcard : N + 2 + N + 1 < Nat.card K := by
    rw [hK]
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have : 2 ^ (2 * m + 1) = 2 ^ (m + 1) * 2 ^ m := by rw [← pow_add]; congr 1; ring
    have h8 : 8 ≤ 2 ^ (m + 1) := by rw [← hN]; exact hN8
    rw [this, ← hN]
    nlinarith
  obtain ⟨t, v, hne, hev⟩ := exists_nonroot_two P hP0 hdeg2 hdeg1 hcard p₀
  refine ⟨t, v, hne, ?_⟩
  have hσ : ∀ x : K, largeReeSigma m x = x ^ N := fun x => by
    simp only [largeReeSigma, hN, pow_succ]; ring_nf
  convert hev using 1
  simp only [P, hσ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, coe_evalRingHom]
  ring

end CFSG.LeanEval.Ore
