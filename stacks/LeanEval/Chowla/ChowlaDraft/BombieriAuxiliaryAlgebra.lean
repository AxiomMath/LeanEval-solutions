module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FrobeniusLinearIndependence
public import LeanEval.Chowla.ChowlaDraft.FrobeniusPoleSeparation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bombieri's auxiliary function: algebra

Algebraic properties of the Frobenius-matrix auxiliary function in Bombieri's proof of the Hasse–Weil bound: nonvanishing from a nonzero coefficient matrix, and being an `r`-th power when coefficients are fixed by `r^2` (e.g. over finite fields of square order).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators WithZero
open WithZero
/-- A nonzero coefficient matrix supplies a nonzero Frobenius row for the
actual valuation noncancellation theorem. -/
theorem frobenius_matrix_auxiliary_ne_zero
    {F K ι κ : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι] [Fintype κ]
    (p n : ℕ) [ExpChar F p] [ExpChar K p] [PerfectRing F p]
    (v : Valuation K ℤᵐ⁰) (f : ι → K) (h : κ → K) (c : ι → κ → F)
    (hh : LinearIndependent F h) (hc : ∃ i j, c i j ≠ 0)
    (a : ι → ℤ) (ha : Function.Injective a) (hf : ∀ i, v (f i)=exp (a i))
    {W : ℤ} {Q : ℕ} (hW : W<(Q : ℤ))
    (hband : ∀ i, (∑ j, c i j • h j^(p^n)) ≠ 0 →
      1 ≤ v (∑ j, c i j • h j^(p^n)) ∧ v (∑ j, c i j • h j^(p^n)) ≤ exp W) :
    (∑ i, f i^Q * (∑ j, c i j • h j^(p^n))) ≠ 0 := by
  classical
  apply frobenius_pole_separation (K := K) v f (fun i => ∑ j, c i j • h j^(p^n)) a ha hf hW hband
  obtain ⟨i,j,hc⟩ := hc
  refine ⟨i, fun hz => hc ?_⟩
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_frobenius_pow (F := F) (K := K) p n hh))
    (c i) hz j
/-- The auxiliary function is an r-th power when its scalar coefficients are fixed by r². -/
theorem frobenius_matrix_auxiliary_power
    {F K ι κ : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι] [Fintype κ]
    (p n : ℕ) [ExpChar K p] (f : ι → K) (h : κ → K) (c : ι → κ → F)
    (hc : ∀ i j, c i j^(p^n*p^n)=c i j) :
    (∑ i, f i^(p^n*p^n) * (∑ j, c i j • h j^(p^n))) =
      (∑ i, f i^(p^n) * (∑ j, (algebraMap F K (c i j))^(p^n)*h j))^(p^n) := by
  classical
  simp only [sum_pow_char_pow p n, mul_pow, ←pow_mul, ←map_pow, hc, Algebra.smul_def]

/-- Actual square-cardinality finite fields supply the coefficient fixed-point identity. -/
theorem finiteField_frobenius_matrix_auxiliary_power
    {F K ι κ : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Fintype ι] [Fintype κ] (p n : ℕ) [ExpChar K p]
    (hcard : Nat.card F=p^n*p^n) (f : ι → K) (h : κ → K) (c : ι → κ → F) :
    (∑ i, f i^(p^n*p^n) * (∑ j, c i j • h j^(p^n))) =
      (∑ i, f i^(p^n) * (∑ j, (algebraMap F K (c i j))^(p^n)*h j))^(p^n) := by
  let := Fintype.ofFinite F
  apply frobenius_matrix_auxiliary_power p n
  intro i j
  rw [←hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

end ChowlaAndTwinPrimeOverFqT
