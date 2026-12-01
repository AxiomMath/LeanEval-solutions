module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PrimeJacobi
public import LeanEval.Chowla.ChowlaDraft.RadicalJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Jacobi symbols and the odd radical

The Jacobi symbol of a polynomial modulo a monic `D` depends only on the odd radical of `D`, and congruence to one modulo the odd radical forces symbol value one; includes existence of units realizing symbol `-1`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {D U P Q : F[X]}

/-- On numerators coprime to the denominator, only odd multiplicities affect Jacobi. -/
theorem jacobiSymbol_eq_oddRadical (hD : D.Monic) {f : F[X]} (hf : IsCoprime D f) :
    jacobiSymbol D f = jacobiSymbol (oddRadical D) f := by
  have hdecomp : D = oddRadical D * squarePart D ^ 2 := by
    simpa [hD.leadingCoeff] using eq_C_leadingCoeff_mul_oddRadical_mul_squarePart_sq D
  have hcop : IsCoprime (squarePart D) f := by
    have := (IsCoprime.mul_left_iff.mp (hdecomp ▸ hf)).2
    exact (IsCoprime.pow_left_iff (by decide : 0 < 2)).mp this
  calc
    jacobiSymbol D f = jacobiSymbol (oddRadical D * squarePart D ^ 2) f :=
      congrArg (fun A ↦ jacobiSymbol A f) hdecomp
    _ = jacobiSymbol (oddRadical D) f * jacobiSymbol (squarePart D) f ^ 2 := by
      rw [jacobiSymbol_mul_left (monic_oddRadical D) ((monic_squarePart D).pow 2),
        pow_two, jacobiSymbol_mul_left (monic_squarePart D) (monic_squarePart D), pow_two]
    _ = jacobiSymbol (oddRadical D) f := by rw [jacobiSymbol_sq_eq_one hcop, mul_one]

/-- Congruence to one modulo the odd radical forces the Jacobi value to be one on units. -/
theorem jacobiSymbol_eq_one_of_oddRadical_dvd (hD : D.Monic)
    (hU : oddRadical D ∣ U) {f : F[X]} (hf : IsCoprime D f) (hcong : U ∣ f - 1) :
    jacobiSymbol D f = 1 := by
  rw [jacobiSymbol_eq_oddRadical hD hf,
    jacobiSymbol_eq_of_dvd_sub (monic_oddRadical D) (hU.trans hcong),
    jacobiSymbol_one_right]

omit [Fintype F] in
/-- Distinct monic irreducibles are coprime. -/
theorem isCoprime_of_distinct_monic_irreducible (hP : P.Monic) (hQ : Q.Monic)
    (hPI : Irreducible P) (hQI : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rcases hPI.isCoprime_or_dvd Q with h | h
  · exact h
  · exact (hne (Polynomial.eq_of_monic_of_associated hP hQ
      (hPI.associated_of_dvd hQI h))).elim

omit [Fintype F] in
/-- A pair of polynomial congruences obtained from Bezout coefficients. -/
theorem exists_polynomial_congruent_pair (h : IsCoprime P Q) (w : F[X]) :
    ∃ f : F[X], P ∣ f - w ∧ Q ∣ f - 1 := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a * P + b * Q * w, ⟨a * (1-w), ?_⟩, ⟨b * (w-1), ?_⟩⟩
  · calc
      a * P + b * Q * w - w = a * P + b * Q * w - (a*P+b*Q)*w := by
        rw [hab, one_mul]
      _ = P * (a * (1-w)) := by ring
  · calc
      a * P + b * Q * w - 1 = a * P + b * Q * w - (a*P+b*Q) := by rw [hab]
      _ = Q * (b * (w-1)) := by ring

/-- Each missing odd-multiplicity prime admits a unit congruent to one modulo `U`
whose Jacobi value is minus one. -/
theorem exists_jacobiSymbol_neg_one_of_mem_oddFactorSet (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hP : P ∈ oddFactorSet D) (hPU : ¬ P ∣ U) :
    ∃ f : F[X], IsCoprime D f ∧ U ∣ f - 1 ∧ jacobiSymbol D f = -1 := by
  have hPS := (Finset.mem_filter.mp hP).1
  have hodd := (Finset.mem_filter.mp hP).2
  obtain ⟨hPI, hPm, hPD⟩ := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
    (Multiset.mem_toFinset.mp hPS)
  let S := (normalizedFactors D).toFinset
  let V : F[X] := ∏ Q ∈ S.erase P, Q
  have hcopV : IsCoprime P V := by
    apply IsCoprime.prod_right
    intro Q hQ
    obtain ⟨hQP, hQS⟩ := Finset.mem_erase.mp hQ
    obtain ⟨hQI, hQm, _⟩ := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
      (Multiset.mem_toFinset.mp hQS)
    exact isCoprime_of_distinct_monic_irreducible hPm hQm hPI hQI hQP.symm
  have hcopU : IsCoprime P U := (hPI.isCoprime_or_dvd U).resolve_right hPU
  obtain ⟨w, hw⟩ := jacobiSymbol_exists_neg_one_of_irreducible hF hPm hPI
  obtain ⟨f, hfw, hf1⟩ := exists_polynomial_congruent_pair (hcopU.mul_right hcopV) w
  have hvalue : jacobiSymbol D f = -1 := by
    rw [jacobiSymbol_eq_prod_normalizedFactors hD]
    have hPvalue : jacobiSymbol P f = -1 :=
      (jacobiSymbol_eq_of_dvd_sub hPm hfw).trans hw
    rw [Finset.prod_eq_single P]
    · rw [hPvalue, hodd.neg_one_pow]
    · intro Q hQS hQP
      have hQV : Q ∣ V := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hQP, hQS⟩)
      have hQm := ((Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
        (Multiset.mem_toFinset.mp hQS)).2.1
      have hQ1 : jacobiSymbol Q f = 1 := by
        rw [jacobiSymbol_eq_of_dvd_sub hQm (hQV.trans ((dvd_mul_left V U).trans hf1)),
          jacobiSymbol_one_right]
      rw [hQ1, one_pow]
    · exact fun hn ↦ (hn hPS).elim
  refine ⟨f, ?_, (dvd_mul_right U V).trans hf1, hvalue⟩
  by_contra hn
  have hz := (jacobiSymbol_eq_zero_iff hD f).mpr hn
  rw [hvalue] at hz
  norm_num at hz

/-- The odd radical is the exact congruence conductor support of Jacobi on units. -/
theorem oddRadical_dvd_iff_jacobiSymbol_eq_one (hF : ringChar F ≠ 2) (hD : D.Monic) :
    oddRadical D ∣ U ↔
      ∀ f : F[X], IsCoprime D f → U ∣ f - 1 → jacobiSymbol D f = 1 := by
  constructor
  · exact fun hU f hf hc ↦ jacobiSymbol_eq_one_of_oddRadical_dvd hD hU hf hc
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hne
      have hp := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
      have hq := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
      exact isCoprime_of_distinct_monic_irreducible hp.2.1 hq.2.1 hp.1 hq.1 hne
    · intro P hP
      by_contra hn
      obtain ⟨f, hf, hcong, hneg⟩ :=
        exists_jacobiSymbol_neg_one_of_mem_oddFactorSet hF hD hP hn
      have hone := h f hf hcong
      rw [hneg] at hone
      norm_num at hone

end ChowlaAndTwinPrimeOverFqT
