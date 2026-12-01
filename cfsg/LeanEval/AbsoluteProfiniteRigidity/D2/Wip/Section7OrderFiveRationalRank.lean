module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# A rational representation of order five with a fixed direction

This file isolates the linear-algebra input used in the full mod-two-image
branch of Section 7.  A nontrivial operator of fifth power one has a
four-dimensional cyclotomic summand.  If it also has a nonzero fixed vector,
the whole representation has dimension at least five.
-/

namespace Submission.Section7OrderFiveRationalRank

open Polynomial

noncomputable section

def orbitFour {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (u : V) : Fin 4 → V :=
  ![u, f u, (f ^ 2) u, (f ^ 3) u]

theorem orbitFour_linearIndependent_of_cyclotomic_five_annihilates
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (u : V) (hu : u ≠ 0)
    (hcycl : (Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)) u = 0) :
    LinearIndependent ℚ (orbitFour f u) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let p : ℚ[X] := C (a 0) + C (a 1) * X +
    C (a 2) * X ^ 2 + C (a 3) * X ^ 3
  have hpann : (Polynomial.aeval f p) u = 0 := by
    simpa [p, orbitFour, pow_succ, Fin.sum_univ_succ, add_assoc] using ha
  have hpzero : p = 0 := by
    by_contra hpne
    have hpdeg : p.natDegree <
        (Polynomial.cyclotomic 5 ℚ).natDegree := by
      rw [Polynomial.natDegree_cyclotomic]
      norm_num
      dsimp only [p]
      apply lt_of_le_of_lt (by compute_degree)
      rw [Nat.totient_prime Nat.prime_five]
      norm_num
    have hnotdvd : ¬Polynomial.cyclotomic 5 ℚ ∣ p :=
      Polynomial.not_dvd_of_natDegree_lt hpne hpdeg
    have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by norm_num)
    have hcop : IsCoprime p (Polynomial.cyclotomic 5 ℚ) := by
      rcases hirr.isCoprime_or_dvd p with hcop | hdvd
      · exact hcop.symm
      · exact (hnotdvd hdvd).elim
    have hdisjoint :=
      Polynomial.disjoint_ker_aeval_of_isCoprime f hcop
    have huBot : u ∈
        ((Polynomial.aeval f p).ker ⊓
          (Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)).ker) :=
      ⟨hpann, hcycl⟩
    have : u ∈ (⊥ : Submodule ℚ V) := by
      rw [← hdisjoint.eq_bot]
      exact huBot
    exact hu (by simpa using this)
  intro i
  fin_cases i
  · have := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hpzero
    simpa [p] using this
  · have := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hpzero
    simpa [p] using this
  · have := congrArg (fun q : ℚ[X] ↦ q.coeff 2) hpzero
    simpa [p] using this
  · have := congrArg (fun q : ℚ[X] ↦ q.coeff 3) hpzero
    simpa [p] using this

theorem five_le_finrank_of_order_five_of_nontrivial_of_fixed
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : Module.End ℚ V) (hpow : f ^ 5 = 1) (hne : f ≠ 1)
    (v : V) (hv : v ≠ 0) (hfix : f v = v) :
    5 ≤ Module.finrank ℚ V := by
  obtain ⟨w, hw⟩ : ∃ w : V, f w ≠ w := by
    by_contra h
    push Not at h
    apply hne
    ext x
    exact h x
  let u : V := f w - w
  have hu : u ≠ 0 := sub_ne_zero.mpr hw
  have hoperator :
      (Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)) * (f - 1) = 0 := by
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [Polynomial.cyclotomic_prime]
    norm_num [Finset.sum_range_succ]
    rw [add_mul, add_mul, add_mul, add_mul]
    simp only [one_mul, pow_succ]
    noncomm_ring
    simpa [pow_succ, sub_eq_add_neg, add_comm, mul_assoc] using
      sub_eq_zero.mpr hpow
  have hcycl :
      (Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)) u = 0 := by
    have happ := DFunLike.congr_fun hoperator w
    simpa [u] using happ
  have hfour : LinearIndependent ℚ (orbitFour f u) :=
    orbitFour_linearIndependent_of_cyclotomic_five_annihilates
      f u hu hcycl
  let N : Module.End ℚ V :=
    Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)
  have hcomm : Commute f N := by
    simpa [N] using
      (Polynomial.commute_X (Polynomial.cyclotomic 5 ℚ)).map
        (Polynomial.aeval f)
  have hiterate (n : ℕ) : N ((f ^ n) u) = 0 := by
    change (N * f ^ n) u = 0
    rw [← (hcomm.pow_left n).eq]
    simp [N, hcycl]
  have hspan : Submodule.span ℚ (Set.range (orbitFour f u)) ≤ N.ker := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    change N (orbitFour f u i) = 0
    fin_cases i
    · simpa [orbitFour] using hiterate 0
    · simpa [orbitFour] using hiterate 1
    · simpa [orbitFour] using hiterate 2
    · simpa [orbitFour] using hiterate 3
  have hfPow (n : ℕ) : (f ^ n) v = v := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, hfix]
  have hNv : N v = (5 : ℚ) • v := by
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    change (Polynomial.aeval f (Polynomial.cyclotomic 5 ℚ)) v = 5 • v
    rw [Polynomial.cyclotomic_prime]
    norm_num [Finset.sum_range_succ, hfPow, hfix]
    module
  have hvnotspan : v ∉ Submodule.span ℚ (Set.range (orbitFour f u)) := by
    intro hvspan
    have hvker : v ∈ N.ker := hspan hvspan
    have hzero : (5 : ℚ) • v = 0 := by
      change N v = 0 at hvker
      simpa only [hNv] using hvker
    exact hv (by simpa using hzero)
  have hfive : LinearIndependent ℚ (Fin.cons v (orbitFour f u)) :=
    hfour.finCons hvnotspan
  simpa using hfive.fintype_card_le_finrank

end

end Submission.Section7OrderFiveRationalRank
