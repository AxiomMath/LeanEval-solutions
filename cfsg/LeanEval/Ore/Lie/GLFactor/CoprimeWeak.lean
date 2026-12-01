module

public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaOdd.Compound
public import LeanEval.Ore.Lie.GLFactor.Eigen
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# `WeakReg` from `IsCoprime (charpoly s) (charpoly s).reverse`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K]

/-- no alternating `Y` fixed by `Y ↦ s Y sᵀ`, plus no eigenvalue 1, gives `WeakReg`. -/
theorem weak_of_altfree (s : Matrix (Fin n) (Fin n) K) (h1 : (s - 1).det ≠ 0)
    (h2 : ∀ Y : Matrix (Fin n) (Fin n) K, (∀ i j, Y i j = - Y j i) → (∀ i, Y i i = 0) →
      s * Y * sᵀ = Y → Y = 0) : WeakReg s := by
  refine ⟨h1, ?_⟩
  intro hz
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  have hy' : compound2 s *ᵥ y = y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hy
    exact sub_eq_zero.1 hy
  set Y : Matrix (Fin n) (Fin n) K := fun a b =>
    if h : a < b then y ⟨(a, b), h⟩ else if h' : b < a then - y ⟨(b, a), h'⟩ else 0 with hYdef
  have hYa : ∀ i j, Y i j = - Y j i := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [hYdef, h, not_lt.2 h.le]
    · subst h; simp [hYdef]
    · simp [hYdef, h, not_lt.2 h.le]
  have hYd : ∀ i, Y i i = 0 := by intro i; simp [hYdef]
  have hYy : ∀ p : Pair n, Y p.1.1 p.1.2 = y p := by
    rintro ⟨⟨a, b⟩, hab⟩
    simp [hYdef, hab]
  have hfix : ∀ a b, (s * Y * sᵀ) a b = Y a b := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · have := compound2_mulVec s Y hYa hYd a b h
      have e : (fun p : Pair n => Y p.1.1 p.1.2) = y := funext hYy
      rw [e, hy'] at this
      rw [← this, ← hYy ⟨(a, b), h⟩]
    · subst h; rw [conj_alt_diag s Y hYa hYd, hYd]
    · have h1 := compound2_mulVec s Y hYa hYd b a h
      have e : (fun p : Pair n => Y p.1.1 p.1.2) = y := funext hYy
      rw [e, hy'] at h1
      rw [alt_conj_antisym s Y hYa a b, ← h1, hYa a b, ← hYy ⟨(b, a), h⟩]
  have hY0 : Y = 0 := h2 Y hYa hYd (by ext a b; exact hfix a b)
  apply hy0
  funext p
  rw [← hYy p, hY0]; rfl

theorem aeval_reverse_eq (s T : Matrix (Fin n) (Fin n) K) (hsT : s * T = 1) (hTs : T * s = 1)
    (f : K[X]) :
    aeval s f.reverse = s ^ f.natDegree * aeval T f := by
  set N := f.natDegree with hN
  have hrN : f.reverse.natDegree ≤ N := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcomm : Commute s T := by unfold Commute SemiconjBy; rw [hsT, hTs]
  have hpow : ∀ i : ℕ, i ≤ N → s ^ N * T ^ i = s ^ (N - i) := by
    intro i hi
    have hsi : s ^ i * T ^ i = 1 := by rw [← hcomm.mul_pow, hsT, one_pow]
    calc s ^ N * T ^ i = s ^ (N - i) * (s ^ i * T ^ i) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
      _ = s ^ (N - i) := by rw [hsi, mul_one]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hrN), aeval_eq_sum_range' (Nat.lt_succ_of_le (le_refl N)),
    Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range (N + 1), s ^ N * (f.coeff i • T ^ i) = f.coeff i • s ^ (N - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Matrix.mul_smul, hpow i (by omega)]
  rw [Finset.sum_congr rfl h1]
  have h2 := Finset.sum_range_reflect (fun i => f.coeff i • s ^ (N - i)) (N + 1)
  rw [← h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi' : i ≤ N := by omega
  have : N + 1 - 1 - i = N - i := by omega
  rw [this, Polynomial.coeff_reverse, Polynomial.revAt_le hi']
  have : N - (N - i) = i := by omega
  rw [this]

theorem aeval_transpose_mul (s T Y : Matrix (Fin n) (Fin n) K) (h : Y * sᵀ = T * Y) (p : K[X])
    (hT : ∀ k : ℕ, Y * (sᵀ) ^ k = T ^ k * Y) :
    Y * aeval sᵀ p = aeval T p * Y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, hT k]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hT k, Matrix.mul_one, Matrix.one_mul]

theorem fixed_zero_of_coprime (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det)
    (hcop : IsCoprime s.charpoly s.charpoly.reverse) (Y : Matrix (Fin n) (Fin n) K)
    (hY : s * Y * sᵀ = Y) : Y = 0 := by
  set T : Matrix (Fin n) (Fin n) K := s⁻¹ with hTdef
  have hsT : s * T = 1 := Matrix.mul_nonsing_inv _ hs
  have hTs : T * s = 1 := Matrix.nonsing_inv_mul _ hs
  have h1 : Y * sᵀ = T * Y := by
    calc Y * sᵀ = (T * s) * (Y * sᵀ) := by rw [hTs, Matrix.one_mul]
      _ = T * (s * Y * sᵀ) := by simp only [Matrix.mul_assoc]
      _ = T * Y := by rw [hY]
  have hpow : ∀ k : ℕ, Y * (sᵀ) ^ k = T ^ k * Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Y * sᵀ ^ (k + 1) = (Y * sᵀ ^ k) * sᵀ := by rw [pow_succ, Matrix.mul_assoc]
        _ = T ^ k * (Y * sᵀ) := by rw [ih, Matrix.mul_assoc]
        _ = T ^ (k + 1) * Y := by rw [h1, ← Matrix.mul_assoc, ← pow_succ]
  set f := s.charpoly with hf
  have hf0 : aeval s f = 0 := Matrix.aeval_self_charpoly s
  have hf1 : aeval sᵀ f = 0 := by
    have := Matrix.aeval_self_charpoly sᵀ
    rwa [Matrix.charpoly_transpose] at this
  have hA : aeval T f * Y = 0 := by
    rw [← aeval_transpose_mul s T Y h1 f hpow, hf1, Matrix.mul_zero]
  have hB : aeval s f.reverse * Y = 0 := by
    rw [aeval_reverse_eq s T hsT hTs f, Matrix.mul_assoc, hA, Matrix.mul_zero]
  obtain ⟨u, v, huv⟩ := hcop
  have key : aeval s (u * f + v * f.reverse) * Y = Y := by
    rw [huv]; simp
  rw [map_add, map_mul, map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hf0, hB] at key
  simpa using key.symm

/-- **`WeakReg` from coprimality with the reverse polynomial.** -/
theorem weak_of_coprime_reverse (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det)
    (hcop : IsCoprime s.charpoly s.charpoly.reverse) : WeakReg s := by
  refine weak_of_altfree s ?_ (fun Y _ _ h => fixed_zero_of_coprime s hs hcop Y h)
  -- det (s - 1) ≠ 0 : `f(1) ≠ 0`
  have hrev : (s.charpoly.reverse).eval 1 = s.charpoly.eval 1 := by
    letI : Invertible (1 : K) := invertibleOne
    have := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) (1 : K) s.charpoly
    rw [invOf_one, one_pow, mul_one] at this
    exact this
  have hf1 : s.charpoly.eval 1 ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Polynomial.eval 1) huv
    simp [h0, hrev] at h1
  intro hd
  apply hf1
  have h1 : (1 - s).det = 0 := by
    have := Matrix.det_neg (s - 1)
    rw [neg_sub] at this
    rw [this, hd, mul_zero]
  rw [Matrix.eval_charpoly]
  simpa using h1

end CFSG.LeanEval.Ore