module

public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.GLCore.SymmConj
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Siegel regularity of a cyclic matrix whose characteristic polynomial is coprime to its reverse
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type} [Field K] {n : ℕ}

lemma aeval_reflect_inv (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det) (N : ℕ) (f : K[X])
    (hf : f.natDegree ≤ N) :
    aeval s⁻¹ (reflect N f) * s ^ N = aeval s f := by
  have i1 : s⁻¹ * s = 1 := Matrix.nonsing_inv_mul _ hs
  have i2 : s * s⁻¹ = 1 := Matrix.mul_nonsing_inv _ hs
  have hcomm : Commute s⁻¹ s := by
    unfold Commute SemiconjBy; rw [i1, i2]
  have key : ∀ i ≤ N, (s⁻¹) ^ i * s ^ N = s ^ (N - i) := by
    intro i hi
    have : s ^ N = s ^ i * s ^ (N - i) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, ← hcomm.mul_pow, i1, one_pow, one_mul]
  have hdeg : (reflect N f).natDegree < N + 1 := by
    have := natDegree_reflect_le (p := f) (N := N)
    omega
  have h1 : aeval s⁻¹ (reflect N f) =
      ∑ i ∈ Finset.range (N + 1), (f.coeff (N - i)) • (s⁻¹) ^ i := by
    rw [aeval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
    rw [coeff_reflect, revAt_le hi']
  have h2 : aeval s f = ∑ i ∈ Finset.range (N + 1), f.coeff i • s ^ i :=
    aeval_eq_sum_range' (by omega) s
  rw [h1, h2, Finset.sum_mul]
  have : ∀ i ∈ Finset.range (N + 1), (f.coeff (N - i) • (s⁻¹) ^ i) * s ^ N =
      f.coeff (N - i) • s ^ (N - i) := by
    intro i hi
    have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
    rw [smul_mul_assoc, key i hi']
  rw [Finset.sum_congr rfl this]
  have := Finset.sum_range_reflect (fun j => f.coeff j • s ^ j) (N + 1)
  simpa using this

lemma aeval_transpose_sr (M : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    aeval Mᵀ p = (aeval M p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    simp [aeval_monomial, Matrix.transpose_smul, Matrix.transpose_pow, Algebra.algebraMap_eq_smul_one]

lemma aeval_comm_B (s B t : Matrix (Fin n) (Fin n) K) (h : s * B = B * t) (p : K[X]) :
    aeval s p * B = B * aeval t p := by
  have hk : ∀ k : ℕ, s ^ k * B = B * t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial k a =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hk k, Matrix.smul_mul, Matrix.mul_smul]

theorem siegelReg_of_coprime {f : K[X]} {s : Matrix (Fin n) (Fin n) K} (hs : IsCyc s f)
    (h0 : f.coeff 0 ≠ 0) (hc : IsCoprime f f.reverse) :
    ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → s * B * sᵀ = B → B = 0 := by
  intro B _ hfix
  have hdet : IsUnit s.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hs.1]
    simp only [Fintype.card_fin]
    exact (isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h0))
  have hdetT : IsUnit sᵀ.det := by rwa [Matrix.det_transpose]
  set t := (sᵀ)⁻¹ with ht
  have hsB : s * B = B * t := by
    have : sᵀ * t = 1 := Matrix.mul_nonsing_inv _ hdetT
    calc s * B = s * B * (sᵀ * t) := by rw [this, Matrix.mul_one]
      _ = (s * B * sᵀ) * t := by rw [Matrix.mul_assoc _ _ t]
      _ = B * t := by rw [hfix]
  have hN : f.natDegree = n := by
    have := hs.1
    rw [← this, Matrix.charpoly_natDegree_eq_dim]; simp
  have i2 : s * s⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcomm : Commute s s⁻¹ := by
    unfold Commute SemiconjBy; rw [Matrix.nonsing_inv_mul _ hdet, i2]
  have h2 : aeval s f = 0 := by
    rw [← hs.2]; exact minpoly.aeval K s
  have hrev : aeval s⁻¹ f.reverse = 0 := by
    have h1 := aeval_reflect_inv s hdet f.natDegree f le_rfl
    rw [h2] at h1
    calc aeval s⁻¹ f.reverse = aeval s⁻¹ f.reverse * (s ^ f.natDegree * (s⁻¹) ^ f.natDegree) := by
          rw [← hcomm.mul_pow, i2, one_pow, Matrix.mul_one]
      _ = (aeval s⁻¹ f.reverse * s ^ f.natDegree) * (s⁻¹) ^ f.natDegree := by rw [Matrix.mul_assoc]
      _ = 0 := by
          have : aeval s⁻¹ f.reverse * s ^ f.natDegree = 0 := h1
          rw [this, Matrix.zero_mul]
  have hrevt : aeval t f.reverse = 0 := by
    rw [ht, ← Matrix.transpose_nonsing_inv, aeval_transpose_sr, hrev, Matrix.transpose_zero]
  have hgB : aeval s f.reverse * B = 0 := by
    rw [aeval_comm_B s B t hsB, hrevt, Matrix.mul_zero]
  obtain ⟨a, b, hab⟩ := hc
  have h3 := congrArg (aeval s) hab
  simp only [map_add, map_mul, map_one, h2, Matrix.mul_zero, zero_add] at h3
  calc B = (aeval s b * aeval s f.reverse) * B := by rw [h3, Matrix.one_mul]
    _ = aeval s b * (aeval s f.reverse * B) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hgB, Matrix.mul_zero]

end CFSG.LeanEval.Ore.GLCore
