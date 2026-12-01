module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact even-moment expansions for unit-supported reciprocal additive sums. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators ComplexConjugate Classical

noncomputable section

/-- The even norm power as a product of two conjugate powers. -/
theorem complex_norm_pow_even (z : ℂ) (n : ℕ) :
    (↑(‖z‖ ^ (2 * n)) : ℂ) = z ^ n * (conj z) ^ n := by
  simp only [← mul_pow, Complex.mul_conj', pow_mul, Complex.ofReal_pow]

/-- Expand an even moment over two ordered tuples, including repeated entries. -/
theorem complex_sum_norm_pow_even {B : Type*} [Fintype B] (z : B → ℂ) (n : ℕ) :
    (↑(‖∑ i, z i‖ ^ (2 * n)) : ℂ) =
      ∑ uv : (Fin n → B) × (Fin n → B),
        (∏ i, z (uv.1 i)) * ∏ i, conj (z (uv.2 i)) := by
  rw [complex_norm_pow_even, map_sum, Fintype.sum_pow, Fintype.sum_pow,
    Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- An outer finite sum commutes with the exact even-moment expansion. -/
theorem complex_even_moment_expansion {A B : Type*} [Fintype B]
    (X : Finset A) (z : A → B → ℂ) (n : ℕ) :
    (↑(∑ x ∈ X, ‖∑ i, z x i‖ ^ (2 * n)) : ℂ) =
      ∑ uv : (Fin n → B) × (Fin n → B), ∑ x ∈ X,
        (∏ i, z x (uv.1 i)) * ∏ i, conj (z x (uv.2 i)) := by
  rw [Complex.ofReal_sum]
  simp_rw [complex_sum_norm_pow_even]
  rw [Finset.sum_comm]

/-- An additive character maps a finite sum to a finite product. -/
theorem addChar_finset_sum {R T I : Type*} [AddCommMonoid R] [CommMonoid T]
    (ψ : AddChar R T) (s : Finset I) (f : I → R) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- A finite product keeps every support condition. -/
theorem prod_supported_addChar {R I : Type*} [AddCommMonoid R] [Fintype I]
    (ψ : AddChar R ℂ) (P : I → Prop) (f : I → R) :
    (∏ i, if P i then ψ (f i) else 0) =
      if ∀ i, P i then ψ (∑ i, f i) else 0 := by
  classical
  by_cases h : ∀ i, P i
  · rw [ite_eq_left h]
    simp only [h, ite_true]
    exact (addChar_finset_sum ψ Finset.univ f).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable {R B : Type*} [CommRing R]

/-- A reciprocal character value, extended by zero at every nonunit denominator. -/
def reciprocalUnitKernel (ψ : AddChar R ℂ) (a : R) (b : B → R) (x : R) (i : B) : ℂ :=
  if IsUnit (x + b i) then ψ (a * Ring.inverse (x + b i)) else 0

/-- Evaluate a tuple product without dropping any nonunit indicators. -/
theorem prod_reciprocalUnitKernel (ψ : AddChar R ℂ) (a : R) (b : B → R)
    (x : R) {I : Type*} [Fintype I] (u : I → B) :
    (∏ i, reciprocalUnitKernel ψ a b x (u i)) =
      if ∀ i, IsUnit (x + b (u i))
      then ψ (a * ∑ i, Ring.inverse (x + b (u i))) else 0 := by
  unfold reciprocalUnitKernel
  convert prod_supported_addChar ψ (fun i => IsUnit (x + b (u i)))
    (fun i => a * Ring.inverse (x + b (u i))) using 1
  · apply Finset.prod_congr rfl
    intro i _
    exact ite_cond_congr rfl
  · rw [← Finset.mul_sum]
    exact ite_cond_congr rfl

variable [Finite R]

/-- The paired tuple product is the reciprocal-difference phase on its full support. -/
theorem reciprocalUnitKernel_pair_product (ψ : AddChar R ℂ) (a : R) (b : B → R)
    (x : R) {I : Type*} [Fintype I] (u v : I → B) :
    (∏ i, reciprocalUnitKernel ψ a b x (u i)) *
        (∏ i, conj (reciprocalUnitKernel ψ a b x (v i))) =
      if ∀ i, IsUnit (x + b (u i)) ∧ IsUnit (x + b (v i))
      then ψ (a * ((∑ i, Ring.inverse (x + b (u i))) -
        ∑ i, Ring.inverse (x + b (v i)))) else 0 := by
  rw [← map_prod, prod_reciprocalUnitKernel, prod_reciprocalUnitKernel]
  by_cases hu : ∀ i, IsUnit (x + b (u i))
  · by_cases hv : ∀ i, IsUnit (x + b (v i))
    · have h : ∀ i, IsUnit (x + b (u i)) ∧ IsUnit (x + b (v i)) :=
        fun i => ⟨hu i, hv i⟩
      rw [ite_eq_left h, ite_eq_left hu, ite_eq_left hv]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · have h : ¬ ∀ i, IsUnit (x + b (u i)) ∧ IsUnit (x + b (v i)) :=
        fun h => hv (fun i => (h i).2)
      rw [ite_eq_right h, ite_eq_right hv, map_zero, mul_zero]
  · have h : ¬ ∀ i, IsUnit (x + b (u i)) ∧ IsUnit (x + b (v i)) :=
      fun h => hu (fun i => (h i).1)
    rw [ite_eq_right h, ite_eq_right hu, zero_mul]

variable [Fintype B]

/-- Exact even-moment identity for an incomplete reciprocal additive sum. -/
theorem reciprocal_even_moment_identity (ψ : AddChar R ℂ) (a : R) (b : B → R)
    (X : Finset R) (n : ℕ) :
    (↑(∑ x ∈ X, ‖∑ i, reciprocalUnitKernel ψ a b x i‖ ^ (2 * n)) : ℂ) =
      ∑ uv : (Fin n → B) × (Fin n → B), ∑ x ∈ X,
        if ∀ i, IsUnit (x + b (uv.1 i)) ∧ IsUnit (x + b (uv.2 i))
        then ψ (a * ((∑ i, Ring.inverse (x + b (uv.1 i))) -
          ∑ i, Ring.inverse (x + b (uv.2 i)))) else 0 := by
  rw [complex_even_moment_expansion]
  simp_rw [reciprocalUnitKernel_pair_product]
  apply Finset.sum_congr rfl
  intro uv _
  apply Finset.sum_congr rfl
  intro x _
  exact ite_cond_congr rfl

/-- The sixth-moment identity used for two triples of reciprocal shifts. -/
theorem reciprocal_sixth_moment_identity (ψ : AddChar R ℂ) (a : R) (b : B → R)
    (X : Finset R) :
    (↑(∑ x ∈ X, ‖∑ i, reciprocalUnitKernel ψ a b x i‖ ^ 6) : ℂ) =
      ∑ uv : (Fin 3 → B) × (Fin 3 → B), ∑ x ∈ X,
        if ∀ i, IsUnit (x + b (uv.1 i)) ∧ IsUnit (x + b (uv.2 i))
        then ψ (a * ((∑ i, Ring.inverse (x + b (uv.1 i))) -
          ∑ i, Ring.inverse (x + b (uv.2 i)))) else 0 :=
  reciprocal_even_moment_identity ψ a b X 3

end

end ChowlaAndTwinPrimeOverFqT
