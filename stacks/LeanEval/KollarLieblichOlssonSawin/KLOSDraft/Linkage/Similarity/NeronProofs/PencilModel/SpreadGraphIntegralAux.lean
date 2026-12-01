module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Height
public import StacksFrontier.RingTheory.Serre.Defs

set_option maxSynthPendingDepth 3

/-!
# A prime ideal in `A[X]` from a pencil of two elements

For a Noetherian normal domain `A` and `a₀ a₁ ∈ A` with `a₁ ≠ 0` such that no height-one prime
contains both `a₀` and `a₁`, the ideal `(a₀ + a₁ X)` of `A[X]` is prime.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Lsim

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- The coefficients of a polynomial `h` over the fraction field with `(a₀ + a₁ X) h` integral are
integral, away from a height-one prime `P` containing at most one of `a₀, a₁`. -/
theorem exists_mul_coeff_mem_range (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (a₀ a₁ : A) (g : A[X]) (h : K[X])
    (hg : g.map (algebraMap A K) = (C (algebraMap A K a₀) + X * C (algebraMap A K a₁)) * h)
    (P : Ideal A) [P.IsPrime] (hP : ¬ (a₀ ∈ P ∧ a₁ ∈ P)) (i : ℕ) :
    ∃ s : A, s ∉ P ∧ ∃ m : A, h.coeff i * algebraMap A K s = algebraMap A K m := by
  have hc : ∀ j, algebraMap A K (g.coeff (j + 1)) =
      algebraMap A K a₀ * h.coeff (j + 1) + algebraMap A K a₁ * h.coeff j := by
    intro j
    have := congrArg (fun q => q.coeff (j + 1)) hg
    simpa [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul] using this
  have hc0 : algebraMap A K (g.coeff 0) = algebraMap A K a₀ * h.coeff 0 := by
    have := congrArg (fun q => q.coeff 0) hg
    simpa [add_mul, mul_assoc, coeff_add, coeff_C_mul] using this
  by_cases h0 : a₀ ∈ P
  · have h1 : a₁ ∉ P := fun h1 => hP ⟨h0, h1⟩
    set n := h.natDegree with hn
    have key : ∀ k j, n + 1 ≤ j + k → ∃ m : A,
        h.coeff j * (algebraMap A K a₁) ^ k = algebraMap A K m := by
      intro k
      induction k with
      | zero =>
        intro j hj
        refine ⟨0, ?_⟩
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
      | succ k ih =>
        intro j hj
        obtain ⟨m, hm⟩ := ih (j + 1) (by omega)
        refine ⟨a₁ ^ k * g.coeff (j + 1) - a₀ * m, ?_⟩
        have e : algebraMap A K a₁ * h.coeff j =
            algebraMap A K (g.coeff (j + 1)) - algebraMap A K a₀ * h.coeff (j + 1) := by
          rw [hc j]; ring
        simp only [map_sub, map_mul, map_pow, ← hm]
        calc h.coeff j * algebraMap A K a₁ ^ (k + 1)
            = (algebraMap A K a₁ * h.coeff j) * algebraMap A K a₁ ^ k := by ring
          _ = _ := by rw [e]; ring
    obtain ⟨m, hm⟩ := key (n + 1) i (by omega)
    exact ⟨a₁ ^ (n + 1), fun h => h1 (‹P.IsPrime›.mem_of_pow_mem _ h), m, by simpa using hm⟩
  · have key : ∀ j, ∃ m : A, h.coeff j * (algebraMap A K a₀) ^ (j + 1) = algebraMap A K m := by
      intro j
      induction j with
      | zero => exact ⟨g.coeff 0, by rw [hc0]; simp; ring⟩
      | succ j ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨a₀ ^ (j + 1) * g.coeff (j + 1) - a₁ * m, ?_⟩
        simp only [map_sub, map_mul, map_pow, ← hm]
        rw [hc j]
        ring
    obtain ⟨m, hm⟩ := key i
    exact ⟨a₀ ^ (i + 1), fun h => h0 (‹P.IsPrime›.mem_of_pow_mem _ h), m, by simpa using hm⟩

/-- `(a₀ + a₁ X)` is prime in `A[X]` when `A` is a Noetherian normal domain, `a₁ ≠ 0`, and no
height-one prime contains both `a₀` and `a₁`. -/
theorem isPrime_span_pencil (a₀ a₁ : A) (h₁ : a₁ ≠ 0)
    (hP : ∀ P : Ideal A, P.IsPrime → P.height = 1 → ¬ (a₀ ∈ P ∧ a₁ ∈ P)) :
    (Ideal.span {(C a₀ + X * C a₁ : A[X])}).IsPrime := by
  let K := FractionRing A
  set f : A[X] := C a₀ + X * C a₁ with hf
  set fK : K[X] := C (algebraMap A K a₀) + X * C (algebraMap A K a₁) with hfK
  have hmap : f.map (algebraMap A K) = fK := by simp [hf, hfK]
  have hdeg : fK.degree = 1 := by
    have : algebraMap A K a₁ ≠ 0 := by simpa using h₁
    rw [hfK, mul_comm, add_comm]
    exact degree_linear this
  have hirr : Irreducible fK := irreducible_of_degree_eq_one hdeg
  have hprime : (Ideal.span {fK}).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have hcomap : Ideal.span {f} = (Ideal.span {fK}).comap (Polynomial.mapRingHom (algebraMap A K)) := by
    ext g
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton, coe_mapRingHom]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.map (algebraMap A K), by rw [Polynomial.map_mul, hmap]⟩
    · rintro ⟨h, hh⟩
      have hg : g.map (algebraMap A K) = (C (algebraMap A K a₀) + X * C (algebraMap A K a₁)) * h := hh
      have hmem : ∀ i, h.coeff i ∈ Set.range (algebraMap A K) := by
        intro i
        have : h.coeff i ∈ (⊥ : Subalgebra A K) := by
          rw [← (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
            (R := A) K).2.1]
          refine Algebra.mem_iInf.mpr fun P => Algebra.mem_iInf.mpr fun hP1 => ?_
          obtain ⟨s, hs, m, hm⟩ := exists_mul_coeff_mem_range K a₀ a₁ g h hg P.asIdeal
            (hP _ P.isPrime hP1) i
          have hs0 : algebraMap A K s ≠ 0 := by
            have : s ≠ 0 := fun h0 => hs (h0 ▸ P.asIdeal.zero_mem)
            simpa using this
          unfold Localization.subalgebra.ofField
          refine ⟨m, s, hs, ?_⟩
          rw [← hm]
          exact (mul_inv_cancel_right₀ hs0 _).symm
        simpa [Algebra.mem_bot] using this
      obtain ⟨h', hh'⟩ := (Polynomial.lifts_iff_coeff_lifts h).2 hmem
      refine ⟨h', ?_⟩
      apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
      rw [Polynomial.map_mul, hmap, hg, ← hh']
      simp [hfK]
  rw [hcomap]
  exact Ideal.comap_isPrime _ _

end KLOS.Lsim

end
