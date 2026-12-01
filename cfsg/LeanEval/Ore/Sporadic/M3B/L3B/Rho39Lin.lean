module

public import Mathlib

/-!
# Centralisers of an element with a cyclic vector and squarefree minimal polynomial

If `Y ∈ M₁₂(𝔽₃)` has a cyclic vector `v` and is killed by a squarefree monic `Φ` of degree 12,
then every `B` commuting with `Y` with `B ^ 3 = 1` equals `1` (the centraliser is
`𝔽₃[Y]`, a product of fields).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open Polynomial Matrix

/-- The Krylov matrix with columns `Y ^ j v`. -/
def krylov (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) (v : Fin 12 → ZMod 3) :
    Matrix (Fin 12) (Fin 12) (ZMod 3) :=
  Matrix.of fun i j => (Y ^ (j : ℕ) *ᵥ v) i

variable {Y : Matrix (Fin 12) (Fin 12) (ZMod 3)} {v : Fin 12 → ZMod 3}
  {K' : Matrix (Fin 12) (Fin 12) (ZMod 3)}

/-- A matrix commuting with `Y` commutes with every polynomial in `Y`. -/
theorem commute_aeval {B : Matrix (Fin 12) (Fin 12) (ZMod 3)} (h : B * Y = Y * B)
    (p : (ZMod 3)[X]) : B * aeval Y p = aeval Y p * B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    rw [aeval_monomial]
    have h1 : Commute B Y := h
    have := (h1.pow_right n).eq
    rw [← mul_assoc, ← Algebra.commutes a B, mul_assoc, this, ← mul_assoc]

/-- If `Y` has a cyclic vector `v` (invertible Krylov matrix), a matrix commuting with `Y` and
killing `v` is zero. -/
theorem eq_zero_of_mulVec (hK : K' * krylov Y v = 1) {N : Matrix (Fin 12) (Fin 12) (ZMod 3)}
    (hN : N * Y = Y * N) (hv : N *ᵥ v = 0) : N = 0 := by
  have h1 : N * krylov Y v = 0 := by
    ext i j
    have hc : N * Y ^ (j : ℕ) = Y ^ (j : ℕ) * N := ((show Commute N Y from hN).pow_right _).eq
    have : (N * krylov Y v) i j = (N *ᵥ (Y ^ (j : ℕ) *ᵥ v)) i := by
      simp [krylov, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv]; simp
  calc N = N * (krylov Y v * K') := by
        rw [mul_eq_one_comm.mp hK]; simp
    _ = 0 := by rw [← Matrix.mul_assoc, h1]; simp

/-- Evaluating a degree `< 12` polynomial at `Y` on `v` is the Krylov matrix applied to its
coefficient vector. -/
theorem aeval_sum_mulVec (c : Fin 12 → ZMod 3) :
    aeval Y (∑ j : Fin 12, C (c j) * X ^ (j : ℕ)) *ᵥ v = krylov Y v *ᵥ c := by
  have e : aeval Y (∑ j : Fin 12, C (c j) * X ^ (j : ℕ)) = ∑ j : Fin 12, c j • Y ^ (j : ℕ) := by
    simp only [map_sum, map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def]
  rw [e]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul,
    krylov, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A polynomial of degree `< 12` is the sum of its coefficients times monomials. -/
theorem sum_coeff (r : (ZMod 3)[X]) (hr : r.natDegree < 12) :
    r = ∑ j : Fin 12, C (r.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [r.as_sum_range' 12 (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (r.coeff j) * X ^ j) 12]
  simp [C_mul_X_pow_eq_monomial]

/-- If `Y` has a cyclic vector and squarefree annihilating polynomial of degree 12, every `B` of
order dividing `3` commuting with `Y` is `1` (centraliser of `Y` is a field of order `3^12` of
exponent coprime to `3`). -/
theorem eq_one_of_cyclic (hK : K' * krylov Y v = 1) {Φ : (ZMod 3)[X]} (hm : Φ.Monic)
    (hd : Φ.natDegree = 12) (hΦ : aeval Y Φ = 0) (hsq : Squarefree Φ)
    {B : Matrix (Fin 12) (Fin 12) (ZMod 3)} (hBY : B * Y = Y * B) (hB3 : B ^ 3 = 1) : B = 1 := by
  have hK2 : krylov Y v * K' = 1 := mul_eq_one_comm.mp hK
  set c : Fin 12 → ZMod 3 := K' *ᵥ (B *ᵥ v) with hc
  set q : (ZMod 3)[X] := ∑ j : Fin 12, C (c j) * X ^ (j : ℕ) with hq
  have hQ : aeval Y q *ᵥ v = B *ᵥ v := by
    rw [hq, aeval_sum_mulVec, hc, Matrix.mulVec_mulVec, hK2, Matrix.one_mulVec]
  have hBQ : B = aeval Y q := by
    have := eq_zero_of_mulVec hK (N := B - aeval Y q) (by
      rw [Matrix.sub_mul, Matrix.mul_sub, hBY, commute_aeval (B := Y) rfl q]) (by
      rw [Matrix.sub_mulVec, hQ, sub_self])
    exact sub_eq_zero.mp this
  have hN3 : aeval Y ((q - 1) ^ 3) = 0 := by
    rw [map_pow, map_sub, map_one, ← hBQ]
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have h3 : (B - 1) ^ 3 = B ^ 3 - 1 ^ 3 :=
      sub_pow_char_of_commute (R := Matrix (Fin 12) (Fin 12) (ZMod 3)) (p := 3)
        (Commute.one_right B)
    refine h3.trans ?_
    rw [hB3, one_pow, sub_self]
  set s := (q - 1) ^ 3 with hs
  set r := s %ₘ Φ with hr
  have hrd : r.natDegree < 12 := by
    have h1 : Φ ≠ 1 := by intro h; rw [h] at hd; simp at hd
    have := natDegree_modByMonic_lt s hm h1
    rw [hd] at this; exact this
  have hrY : aeval Y r = 0 := by
    have : r = s - Φ * (s /ₘ Φ) := by
      have := modByMonic_add_div s Φ
      rw [hr]; linear_combination this
    rw [this, map_sub, map_mul, hΦ, hN3, zero_mul]
    exact sub_self _
  have hr0 : r = 0 := by
    have h1 : krylov Y v *ᵥ (fun j : Fin 12 => r.coeff j) = 0 := by
      rw [← aeval_sum_mulVec, ← sum_coeff r hrd, hrY]; simp
    have h2 : (fun j : Fin 12 => r.coeff j) = 0 := by
      calc _ = (K' * krylov Y v) *ᵥ (fun j : Fin 12 => r.coeff j) := by rw [hK, one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h1]; simp
    rw [sum_coeff r hrd]
    simp [fun j : Fin 12 => congrFun h2 j]
  have hdvd : Φ ∣ (q - 1) ^ 3 := by
    rw [← modByMonic_eq_zero_iff_dvd hm]; exact hr0
  have hdvd1 : Φ ∣ q - 1 :=
    (hsq.dvd_pow_iff_dvd (by norm_num)).mp hdvd
  obtain ⟨t, ht⟩ := hdvd1
  have : aeval Y (q - 1) = 0 := by rw [ht, map_mul, hΦ]; simp
  rw [map_sub, map_one, ← hBQ] at this
  exact sub_eq_zero.mp this

end CFSG.LeanEval.Ore.M3B
