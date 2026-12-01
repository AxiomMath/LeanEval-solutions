module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NormResultant
public import LeanEval.Chowla.ChowlaDraft.PolynomialCharacterCRT

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Euler totient function for polynomials

Defines `polynomialTotient M = |(F[X]/M)ˣ|`, shows it is multiplicative on coprime arguments and positive, and identifies reduced residues with units of the quotient ring.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- Polynomial Euler totient counts the invertible residue classes. -/
noncomputable def polynomialTotient (M : F[X]) : ℕ :=
  Nat.card (F[X] ⧸ Ideal.span {M})ˣ

/-- A unit modulus has one residue-ring unit, including the zero-ring convention. -/
theorem polynomialTotient_eq_one_of_isUnit {M : F[X]} (hM : IsUnit M) :
    polynomialTotient M = 1 := by
  let : Subsingleton (F[X] ⧸ Ideal.span {M}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hM)
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

@[simp] theorem polynomialTotient_one : polynomialTotient (1 : F[X]) = 1 :=
  polynomialTotient_eq_one_of_isUnit isUnit_one

/-- Polynomial totient is multiplicative on coprime moduli. -/
theorem polynomialTotient_mul {A B : F[X]} (h : IsCoprime A B) :
    polynomialTotient (A*B) = polynomialTotient A * polynomialTotient B := by
  change Nat.card (F[X] ⧸ Ideal.span {A*B})ˣ =
    Nat.card (F[X] ⧸ Ideal.span {A})ˣ * Nat.card (F[X] ⧸ Ideal.span {B})ˣ
  rw [Nat.card_congr (((Units.mapEquiv (polynomialQuotientCRT h).toMulEquiv).trans
    MulEquiv.prodUnits).toEquiv), Nat.card_prod]

/-- A polynomial residue class is a unit exactly when its numerator is coprime to
the modulus. This does not require a monic or nonzero modulus. -/
theorem polynomial_quotient_mk_isUnit_iff_isCoprime (M f : F[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) f) ↔ IsCoprime M f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
      (↑(u⁻¹) : F[X] ⧸ Ideal.span {M})
    have hfg : Ideal.Quotient.mk (Ideal.span {M}) (f*g-1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu, hg]
      simp
    obtain ⟨k, hk⟩ := (Ideal.Quotient.eq_zero_iff_dvd M (f*g-1)).mp hfg
    refine ⟨-k, g, ?_⟩
    calc
      -k*M+g*f = f*g-M*k := by ring
      _ = 1 := by rw [← hk]; ring
  · intro h
    have hm := h.map (Ideal.Quotient.mk (Ideal.span {M}))
    have hM : Ideal.Quotient.mk (Ideal.span {M}) M = 0 :=
      (Ideal.Quotient.eq_zero_iff_dvd M M).mpr dvd_rfl
    rwa [hM, isCoprime_zero_left] at hm

/-- Reduced representatives of degree below a monic modulus correspond to its units. -/
noncomputable def reducedResidueEquivUnits {M : F[X]} (hM : M.Monic) :
    {r : Polynomial.degreeLT F M.natDegree // IsCoprime M (r : F[X])} ≃
      (F[X] ⧸ Ideal.span {M})ˣ :=
  ((AdjoinRoot.degreeLTEquiv hM).toEquiv.subtypeEquiv (by
    intro r
    change IsCoprime M (r : F[X]) ↔
      IsUnit (Ideal.Quotient.mk (Ideal.span {M}) (r : F[X]))
    exact (polynomial_quotient_mk_isUnit_iff_isCoprime M r).symm)).trans
      Submonoid.unitsTypeEquivIsUnitSubmonoid.symm.toEquiv

/-- Totient is exactly the number of reduced residue polynomials of bounded degree. -/
theorem card_reduced_residues_eq_polynomialTotient {M : F[X]} (hM : M.Monic) :
    Nat.card {r : Polynomial.degreeLT F M.natDegree // IsCoprime M (r : F[X])} =
      polynomialTotient M :=
  Nat.card_congr (reducedResidueEquivUnits hM)

variable [Finite F]

/-- Every nonzero modulus has a positive totient. -/
theorem polynomialTotient_pos {M : F[X]} (hM : M ≠ 0) : 0 < polynomialTotient M := by
  let : FiniteDimensional F (AdjoinRoot M) := (AdjoinRoot.powerBasis hM).finite
  let : Finite (AdjoinRoot M) := Module.finite_of_finite F
  change 0 < Nat.card (AdjoinRoot M)ˣ
  exact Nat.card_pos

omit [Finite F] in
/-- At an irreducible modulus, all residue classes except zero are units. -/
theorem polynomialTotient_of_irreducible {P : F[X]} (hP : Irreducible P) :
    polynomialTotient P = Nat.card F ^ P.natDegree - 1 := by
  let : Fact (Irreducible P) := ⟨hP⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  change Nat.card (AdjoinRoot P)ˣ = _
  rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F)]
  change Nat.card F ^ Module.finrank F (F[X] ⧸ Ideal.span {P}) - 1 = _
  rw [finrank_quotient_span_eq_natDegree]

end ChowlaAndTwinPrimeOverFqT
