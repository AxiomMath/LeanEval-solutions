module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PrimitiveQuadraticCharacter

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Factorization of a quadratic character by its conductor

For a squarefree monic `E` and a quadratic character `χ` modulo `E`, splits `E` into the active conductor and the inactive modulus, and shows these are monic, multiply to `E`, and are squarefree and coprime.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open scoped Polynomial BigOperators Classical

section Product
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- Principal quotient characters multiply over any finite monic product, on all residues. -/
theorem principal_quotient_prod (P : ι → F[X]) (hP : ∀ i, (P i).Monic) (f : F[X]) :
    (1 : MulChar (F[X] ⧸ Ideal.span {∏ i, P i}) ℤ)
      (Ideal.Quotient.mk (Ideal.span {∏ i, P i}) f) =
      ∏ i, (1 : MulChar (F[X] ⧸ Ideal.span {P i}) ℤ)
        (Ideal.Quotient.mk (Ideal.span {P i}) f) := by
  let hprod := Polynomial.monic_prod_of_monic Finset.univ P (fun i _ => hP i)
  by_cases hc : IsCoprime (∏ i, P i) f
  · rw [MulChar.one_apply ((isUnit_mk_iff_isCoprime hprod f).mpr hc)]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact MulChar.one_apply ((isUnit_mk_iff_isCoprime (hP i) f).mpr
      ((IsCoprime.prod_left_iff.mp hc) i (Finset.mem_univ i)))
  · rw [MulChar.map_nonunit _ (by simpa only [isUnit_mk_iff_isCoprime hprod f] using hc)]
    have hi : ∃ i, ¬ IsCoprime (P i) f := by
      by_contra hn
      apply hc
      apply IsCoprime.prod_left
      simpa using hn
    obtain ⟨i, hi⟩ := hi
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact MulChar.map_nonunit _ (by simpa only [isUnit_mk_iff_isCoprime (hP i) f] using hi)
end Product

section Conductor
variable {F : Type*} [Field F] {E : F[X]}

/-- Active prime indices are read from the actual character's CRT local factors. -/
def quadraticActiveIndices (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : Finset (polynomialPrimeIndex E) :=
  Finset.univ.filter (fun i => squarefreeLocalCharacter hE hs χ i ≠ 1)

/-- The conductor candidate is the actual product of all active prime factors. -/
def quadraticActiveConductor (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : F[X] :=
  ∏ i ∈ quadraticActiveIndices hE hs χ, (i : F[X])

/-- The omitted factor consists exactly of principal local components. -/
def quadraticInactiveModulus (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : F[X] :=
  ∏ i ∈ (quadraticActiveIndices hE hs χ)ᶜ, (i : F[X])

/-- The active conductor is monic. -/
theorem quadraticActiveConductor_monic (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : (quadraticActiveConductor hE hs χ).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => (polynomialPrimeIndex_spec hE i).2)

/-- The inactive modulus is monic. -/
theorem quadraticInactiveModulus_monic (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : (quadraticInactiveModulus hE hs χ).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => (polynomialPrimeIndex_spec hE i).2)

/-- Active and inactive products reconstruct the original squarefree modulus exactly. -/
theorem quadratic_conductor_mul_inactive (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    quadraticActiveConductor hE hs χ * quadraticInactiveModulus hE hs χ = E := by
  change (∏ i ∈ quadraticActiveIndices hE hs χ, (i : F[X])) *
    (∏ i ∈ (quadraticActiveIndices hE hs χ)ᶜ, (i : F[X])) = E
  rw [Finset.prod_mul_prod_compl, polynomialPrimeIndex_prod hE hs]

/-- Both factors are squarefree and coprime, including empty active or inactive support. -/
theorem quadratic_conductor_squarefree_coprime (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    Squarefree (quadraticActiveConductor hE hs χ) ∧
      Squarefree (quadraticInactiveModulus hE hs χ) ∧
      IsCoprime (quadraticActiveConductor hE hs χ) (quadraticInactiveModulus hE hs χ) := by
  have h : Squarefree (quadraticActiveConductor hE hs χ * quadraticInactiveModulus hE hs χ) :=
    (quadratic_conductor_mul_inactive hE hs χ).symm ▸ hs
  exact ⟨h.of_mul_left, h.of_mul_right, (IsRelPrime.of_squarefree_mul h).isCoprime⟩

variable [Fintype F]

/-- Actual conductor factorization retains the principal factor's zero extension at nonunits. -/
theorem quadratic_conductor_factorization (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {E}) f) =
      quotientJacobi (quadraticActiveConductor_monic hE hs χ)
        (Ideal.Quotient.mk (Ideal.span {quadraticActiveConductor hE hs χ}) f) *
      (1 : MulChar (F[X] ⧸ Ideal.span {quadraticInactiveModulus hE hs χ}) ℤ)
        (Ideal.Quotient.mk (Ideal.span {quadraticInactiveModulus hE hs χ}) f) := by
  let A := quadraticActiveIndices hE hs χ
  have ha : jacobiSymbol (quadraticActiveConductor hE hs χ) f =
      ∏ i ∈ A, squarefreeLocalCharacter hE hs χ i (Ideal.Quotient.mk (Ideal.span {(i : F[X])}) f) := by
    change jacobiSymbol (∏ i ∈ A, (i : F[X])) f = _
    rw [← Finset.prod_coe_sort A (fun i => (i : F[X])),
      jacobiSymbol_fintype_prod (fun i : A => (polynomialPrimeIndex_spec hE i.val).2),
      Finset.prod_coe_sort A (fun i : polynomialPrimeIndex E => jacobiSymbol (i : F[X]) f)]
    apply Finset.prod_congr rfl
    intro i hi
    have hn : squarefreeLocalCharacter hE hs χ i ≠ 1 := (Finset.mem_filter.mp hi).2
    have he := irreducible_quadratic_mulChar_eq_quotientJacobi hF
      (polynomialPrimeIndex_spec hE i).2 (polynomialPrimeIndex_spec hE i).1
      (show (squarefreeLocalCharacter hE hs χ i).IsQuadratic from fun x => hχ _) hn
    rw [he]
    rfl
  have hd : (1 : MulChar (F[X] ⧸ Ideal.span {quadraticInactiveModulus hE hs χ}) ℤ)
      (Ideal.Quotient.mk _ f) =
      ∏ i ∈ Aᶜ, squarefreeLocalCharacter hE hs χ i (Ideal.Quotient.mk (Ideal.span {(i : F[X])}) f) := by
    change (1 : MulChar (F[X] ⧸ Ideal.span {∏ i ∈ Aᶜ, (i : F[X])}) ℤ) (Ideal.Quotient.mk _ f) = _
    rw [← Finset.prod_coe_sort Aᶜ (fun i => (i : F[X])),
      principal_quotient_prod _ (fun i : ↥(Aᶜ) => (polynomialPrimeIndex_spec hE i.val).2),
      Finset.prod_coe_sort Aᶜ (fun i : polynomialPrimeIndex E =>
        (1 : MulChar (F[X] ⧸ Ideal.span {(i : F[X])}) ℤ) (Ideal.Quotient.mk _ f))]
    apply Finset.prod_congr rfl
    intro i hi
    have hn : squarefreeLocalCharacter hE hs χ i = 1 := by
      have hn := Finset.mem_compl.mp hi
      simpa [A, quadraticActiveIndices] using hn
    rw [hn]
  rw [quotientJacobi_mk, ha, hd, Finset.prod_mul_prod_compl,
    squarefreeLocalCharacter_eval hE hs]

/-- The actual active conductor carries a primitive Jacobi character. -/
theorem quadratic_conductor_primitive (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    SquarefreeQuotientPrimitive (quadraticActiveConductor_monic hE hs χ)
      (quadratic_conductor_squarefree_coprime hE hs χ).1
      (quotientJacobi (quadraticActiveConductor_monic hE hs χ)) :=
  quotientJacobi_squarefree_primitive hF _ _

/-- If the original quadratic character is nonprincipal then its active conductor character is too. -/
theorem quadratic_conductor_nonprincipal (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (hnχ : χ ≠ 1) :
    quotientJacobi (quadraticActiveConductor_monic hE hs χ) ≠ 1 := by
  intro hprincipal
  apply hnχ
  apply MulChar.ext
  intro u
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {E})
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {E}) f) := hf.symm ▸ u.isUnit
  have hcop := (isUnit_mk_iff_isCoprime hE f).mp hu
  rw [← quadratic_conductor_mul_inactive hE hs χ, IsCoprime.mul_left_iff] at hcop
  rw [← hf, quadratic_conductor_factorization hF hE hs hχ f, hprincipal,
    MulChar.one_apply ((isUnit_mk_iff_isCoprime (quadraticActiveConductor_monic hE hs χ) f).mpr hcop.1),
    MulChar.one_apply ((isUnit_mk_iff_isCoprime (quadraticInactiveModulus_monic hE hs χ) f).mpr hcop.2),
    MulChar.one_apply hu, mul_one]
end Conductor
end
end ChowlaAndTwinPrimeOverFqT
