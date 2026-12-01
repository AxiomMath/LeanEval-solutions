module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NormResultant
public import LeanEval.Chowla.ChowlaDraft.QuotientJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Jacobi symbols of irreducible polynomials

For irreducible monic `P` in odd characteristic, the resultant map is surjective and the Jacobi symbol modulo `P` takes the value `-1`, so the quadratic character is nontrivial.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F] [Fintype F] {P : F[X]}

/-- At an irreducible monic modulus, the resultant attains every base-field value. -/
theorem monic_irreducible_resultant_surjective (hP : P.Monic) (hI : Irreducible P) :
    Function.Surjective (fun f : F[X] ↦ P.resultant f) := by
  let : Fact (Irreducible P) := ⟨hI⟩
  let : Finite (Polynomial.degreeLT F P.natDegree) :=
    Finite.of_equiv (Fin P.natDegree → F) (Polynomial.degreeLTEquiv F P.natDegree).symm.toEquiv
  let : Finite (AdjoinRoot P) :=
    Finite.of_equiv (Polynomial.degreeLT F P.natDegree) (AdjoinRoot.degreeLTEquiv hP).toEquiv
  intro a
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective F (AdjoinRoot P) a
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨f, (AdjoinRoot.norm_mk_eq_resultant hP f).symm.trans hx⟩

/-- The prime-modulus Jacobi symbol takes the value `-1` in odd characteristic. -/
theorem jacobiSymbol_exists_neg_one_of_irreducible (hF : ringChar F ≠ 2)
    (hP : P.Monic) (hI : Irreducible P) : ∃ f : F[X], jacobiSymbol P f = -1 := by
  classical
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
  obtain ⟨f, hf⟩ := monic_irreducible_resultant_surjective hP hI a
  exact ⟨f, by simpa only [jacobiSymbol, hf] using ha⟩

/-- The Jacobi character modulo a monic irreducible polynomial is nonprincipal. -/
theorem quotientJacobi_ne_one_of_irreducible (hF : ringChar F ≠ 2)
    (hP : P.Monic) (hI : Irreducible P) : quotientJacobi hP ≠ 1 := by
  obtain ⟨f, hf⟩ := jacobiSymbol_exists_neg_one_of_irreducible hF hP hI
  let x := Ideal.Quotient.mk (Ideal.span {P}) f
  have hx : IsUnit x := by
    by_contra hn
    have hz := (quotientJacobi_eq_zero_iff hP x).mpr hn
    change jacobiSymbol P f = 0 at hz
    rw [hf] at hz
    norm_num at hz
  intro h
  have he := congrArg (fun χ : MulChar (F[X] ⧸ Ideal.span {P}) ℤ ↦ χ x) h
  rw [MulChar.one_apply hx] at he
  change jacobiSymbol P f = 1 at he
  rw [hf] at he
  norm_num at he

/-- Characteristic-zero transport preserves prime-modulus nonprincipality. -/
theorem quotientJacobiCast_ne_one_of_irreducible {T : Type*} [CommRing T] [CharZero T]
    (hF : ringChar F ≠ 2) (hP : P.Monic) (hI : Irreducible P) :
    quotientJacobiCast (T := T) hP ≠ 1 := by
  exact fun h ↦ quotientJacobi_ne_one_of_irreducible hF hP hI
    ((quotientJacobiCast_eq_one_iff hP).mp h)

end ChowlaAndTwinPrimeOverFqT
