module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialCharacterCRT

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Finite products of characters and polynomial CRT

Finite products `mulCharPi` of multiplicative characters, their principality and quadraticity, and the finite polynomial Chinese remainder equivalence `polynomialQuotientFiniteCRT` with common-representative lemmas.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

section Product

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, CommMonoid (A i)]
variable {T : Type*} [CommMonoidWithZero T]

/-- The finite product of characters is a character of the product monoid. -/
noncomputable def mulCharPi (χ : ∀ i, MulChar (A i) T) : MulChar (∀ i, A i) T where
  toMonoidHom :=
    { toFun := fun x => ∏ i, χ i (x i)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  map_nonunit' x hx := by
    classical
    obtain ⟨i, hi⟩ := not_forall.mp (fun h => hx (Pi.isUnit_iff.mpr h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((χ i).map_nonunit hi)

@[simp] theorem mulCharPi_apply (χ : ∀ i, MulChar (A i) T) (x : ∀ i, A i) :
    mulCharPi χ x = ∏ i, χ i (x i) := rfl

/-- Inserting one coordinate recovers exactly the corresponding character. -/
theorem mulCharPi_apply_single (χ : ∀ i, MulChar (A i) T) (i : ι) (x : A i)
    [DecidableEq ι] : mulCharPi χ (Pi.mulSingle i x) = χ i x := by
  rw [mulCharPi_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · simp

/-- The product character is principal exactly when every factor is principal. -/
theorem mulCharPi_eq_one_iff (χ : ∀ i, MulChar (A i) T) :
    mulCharPi χ = 1 ↔ ∀ i, χ i = 1 := by
  classical
  constructor
  · intro h i
    apply MulChar.ext
    intro u
    have hu : IsUnit (Pi.mulSingle i (u : A i)) := by
      apply Pi.isUnit_iff.mpr
      intro j
      by_cases hji : j=i
      · subst j
        simp
      · simp [Pi.mulSingle_eq_of_ne hji]
    have he := congrArg (fun η : MulChar (∀ i, A i) T => η (Pi.mulSingle i (u : A i))) h
    rw [mulCharPi_apply_single, MulChar.one_apply hu] at he
    rw [MulChar.one_apply u.isUnit]
    exact he
  · intro h
    apply MulChar.ext
    intro u
    rw [mulCharPi_apply, MulChar.one_apply u.isUnit]
    apply Finset.prod_eq_one
    intro i _
    rw [h i]
    exact MulChar.one_apply ((Pi.isUnit_iff.mp u.isUnit) i)

end Product

/-- Products of quadratic characters remain quadratic, even on nonunits. -/
theorem mulCharPi_isQuadratic {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, CommMonoid (A i)] {T : Type*} [CommRing T]
    (χ : ∀ i, MulChar (A i) T) (hχ : ∀ i, (χ i).IsQuadratic) :
    (mulCharPi χ).IsQuadratic := by
  intro x
  change (∏ i, χ i (x i)) = 0 ∨ (∏ i, χ i (x i)) = 1 ∨ (∏ i, χ i (x i)) = -1
  apply Finset.prod_induction (fun i => χ i (x i)) (fun z : T => z=0 ∨ z=1 ∨ z= -1)
  · intro a b ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]
  · exact Or.inr (Or.inl rfl)
  · intro i _
    exact hχ i (x i)

section Polynomial

variable {ι F : Type*} [Fintype ι] [CommRing F] {E : ι → F[X]}

/-- Finite polynomial CRT, including the empty product and unit moduli. -/
noncomputable def polynomialQuotientFiniteCRT
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j))) :
    (F[X] ⧸ Ideal.span {∏ i, E i}) ≃+* (∀ i, F[X] ⧸ Ideal.span {E i}) :=
  (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton hE).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun i => Ideal.span {E i})
      (fun _ _ hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hE hij)))

@[simp] theorem polynomialQuotientFiniteCRT_mk
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j))) (f : F[X]) :
    polynomialQuotientFiniteCRT hE (Ideal.Quotient.mk (Ideal.span {∏ i, E i}) f) =
      fun i => Ideal.Quotient.mk (Ideal.span {E i}) f := by
  change Ideal.quotientInfToPiQuotient (fun i => Ideal.span {E i})
    ((Ideal.quotEquivOfEq (Ideal.iInf_span_singleton hE).symm)
      (Ideal.Quotient.mk (Ideal.span {∏ i, E i}) f)) = _
  rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfToPiQuotient_mk]

/-- Every finite family of residues has a common polynomial representative. -/
theorem exists_polynomial_simultaneous_residues
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j))) (w : ι → F[X]) :
    ∃ W : F[X], ∀ i,
      Ideal.Quotient.mk (Ideal.span {E i}) W = Ideal.Quotient.mk (Ideal.span {E i}) (w i) := by
  let e := polynomialQuotientFiniteCRT hE
  obtain ⟨W, hW⟩ := Ideal.Quotient.mk_surjective
    (e.symm (fun i => Ideal.Quotient.mk (Ideal.span {E i}) (w i)))
  have he := congrArg e hW
  rw [e.apply_symm_apply] at he
  change polynomialQuotientFiniteCRT hE _ = _ at he
  rw [polynomialQuotientFiniteCRT_mk] at he
  exact ⟨W, fun i => congrFun he i⟩

variable {T : Type*} [CommMonoidWithZero T]

/-- The character assembled from finitely many coprime polynomial moduli. -/
noncomputable def polynomialFiniteCharacter
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T) :
    MulChar (F[X] ⧸ Ideal.span {∏ i, E i}) T :=
  mulCharDomainEquiv (polynomialQuotientFiniteCRT hE).symm.toMulEquiv (mulCharPi χ)

@[simp] theorem polynomialFiniteCharacter_mk
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T) (f : F[X]) :
    polynomialFiniteCharacter hE χ (Ideal.Quotient.mk (Ideal.span {∏ i, E i}) f) =
      ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {E i}) f) := by
  simp [polynomialFiniteCharacter]

/-- Finite CRT assembly preserves exactly which components are principal. -/
theorem polynomialFiniteCharacter_eq_one_iff
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T) :
    polynomialFiniteCharacter hE χ = 1 ↔ ∀ i, χ i = 1 := by
  rw [polynomialFiniteCharacter, (mulCharDomainEquiv _).map_eq_one_iff,
    mulCharPi_eq_one_iff]

/-- A single nonprincipal component forces the assembled character to be nonprincipal. -/
theorem polynomialFiniteCharacter_ne_one_of_factor
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T) {i : ι} (hi : χ i ≠ 1) :
    polynomialFiniteCharacter hE χ ≠ 1 :=
  fun h => hi ((polynomialFiniteCharacter_eq_one_iff hE χ).mp h i)

/-- Independent shifts become a single shift after finite CRT assembly. -/
theorem exists_polynomialFiniteCharacter_shift
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T) (w : ι → F[X]) :
    ∃ W : F[X], ∀ s : F[X],
      polynomialFiniteCharacter hE χ (Ideal.Quotient.mk (Ideal.span {∏ i, E i}) (W+s)) =
        ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {E i}) (w i+s)) := by
  obtain ⟨W, hW⟩ := exists_polynomial_simultaneous_residues hE w
  refine ⟨W, fun s => ?_⟩
  rw [polynomialFiniteCharacter_mk]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  rw [map_add, map_add, hW i]

end Polynomial

/-- Quadraticity is retained in finite polynomial CRT assembly. -/
theorem polynomialFiniteCharacter_isQuadratic {ι F T : Type*} [Fintype ι]
    [CommRing F] [CommRing T] {E : ι → F[X]}
    (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) T)
    (hχ : ∀ i, (χ i).IsQuadratic) : (polynomialFiniteCharacter hE χ).IsQuadratic := by
  intro x
  exact mulCharPi_isQuadratic χ hχ ((polynomialQuotientFiniteCRT hE) x)

/-- Finite shifted quadratic factors assemble into a single quadratic character and
shift, with the exact principality criterion. -/
theorem exists_finite_shifted_quadratic_character {ι F : Type*} [Fintype ι] [CommRing F]
    {E : ι → F[X]} (hE : Pairwise (fun i j => IsCoprime (E i) (E j)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {E i}) ℤ)
    (hχ : ∀ i, (χ i).IsQuadratic) (w : ι → F[X]) :
    ∃ η : MulChar (F[X] ⧸ Ideal.span {∏ i, E i}) ℤ,
      η.IsQuadratic ∧ (η = 1 ↔ ∀ i, χ i = 1) ∧ ∃ W : F[X], ∀ s : F[X],
        η (Ideal.Quotient.mk (Ideal.span {∏ i, E i}) (W+s)) =
          ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {E i}) (w i+s)) := by
  exact ⟨polynomialFiniteCharacter hE χ, polynomialFiniteCharacter_isQuadratic hE χ hχ,
    polynomialFiniteCharacter_eq_one_iff hE χ, exists_polynomialFiniteCharacter_shift hE χ w⟩

end ChowlaAndTwinPrimeOverFqT
