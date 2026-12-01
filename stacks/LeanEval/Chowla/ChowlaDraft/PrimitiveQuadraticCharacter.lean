module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterCRT
public import LeanEval.Chowla.ChowlaDraft.PrimeJacobi
public import LeanEval.Chowla.ChowlaDraft.TotientEulerFactors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Primitive quadratic characters

Uniqueness of the quadratic multiplicative character, its identification with the Jacobi symbol at irreducibles, and decomposition of characters of a product ring into coordinate characters, with local characters at polynomials.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open scoped Polynomial BigOperators Classical

/-- A finite cyclic unit group has at most one nonprincipal quadratic character. -/
theorem quadratic_mulChar_unique {R : Type*} [CommMonoid R] [Finite Rˣ]
    [IsCyclic Rˣ] {χ ψ : MulChar R ℤ} (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic)
    (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1) : χ = ψ := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Rˣ)
  have hpow (u : Rˣ) : ∃ n : ℕ, g ^ n = u := by
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg u))
    exact ⟨n, hn⟩
  have hgen (η : MulChar R ℤ) (hη : η.IsQuadratic) (hnη : η ≠ 1) : η g = -1 := by
    rcases hη g with hz | ho | hm
    · exact ((MulChar.apply_ne_zero_iff.mpr g.isUnit) hz).elim
    · exfalso
      apply hnη
      apply MulChar.ext
      intro u
      obtain ⟨n, rfl⟩ := hpow u
      simp [Units.val_pow_eq_pow_val, map_pow, ho]
    · exact hm
  apply MulChar.ext
  intro u
  obtain ⟨n, rfl⟩ := hpow u
  simp only [Units.val_pow_eq_pow_val, map_pow, hgen χ hχ hnχ, hgen ψ hψ hnψ]

/-- Every nonprincipal integer-valued quadratic character of an odd finite field
is its canonical quadratic character, including at zero. -/
theorem finiteField_quadratic_mulChar_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : MulChar F ℤ} (hχ : χ.IsQuadratic) (hnχ : χ ≠ 1) :
    χ = quadraticChar F := by
  classical
  exact quadratic_mulChar_unique hχ (quadraticChar_isQuadratic F) hnχ
    (quadraticChar_ne_one hF)

/-- At a monic irreducible modulus every nonprincipal quadratic character is Jacobi.
Irreducibility need not mean a linear, split modulus. -/
theorem irreducible_quadratic_mulChar_eq_quotientJacobi
    {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {P : F[X]} (hP : P.Monic) (hI : Irreducible P)
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) ℤ} (hχ : χ.IsQuadratic) (hnχ : χ ≠ 1) :
    χ = quotientJacobi hP := by
  let : Fact (Irreducible P) := ⟨hI⟩
  let : Finite (Polynomial.degreeLT F P.natDegree) :=
    Finite.of_equiv (Fin P.natDegree → F) (Polynomial.degreeLTEquiv F P.natDegree).symm.toEquiv
  let : Finite (AdjoinRoot P) :=
    Finite.of_equiv (Polynomial.degreeLT F P.natDegree) (AdjoinRoot.degreeLTEquiv hP).toEquiv
  exact quadratic_mulChar_unique (R := AdjoinRoot P) hχ (quotientJacobi_isQuadratic hP) hnχ
    (quotientJacobi_ne_one_of_irreducible hF hP hI)

section Coordinates
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, CommMonoid (A i)]
variable {T : Type*} [CommMonoidWithZero T]

/-- An arbitrary character's actual restriction to a product coordinate. -/
def mulCharCoordinateGeneral (η : MulChar (∀ i, A i) T) (i : ι) : MulChar (A i) T where
  toMonoidHom := η.toMonoidHom.comp (MonoidHom.mulSingle A i)
  map_nonunit' x hx := η.map_nonunit (fun h => hx (by
    simpa using (Pi.isUnit_iff.mp h) i))

@[simp] theorem mulCharCoordinateGeneral_apply (η : MulChar (∀ i, A i) T)
    (i : ι) (x : A i) : mulCharCoordinateGeneral η i x = η (Pi.mulSingle i x) := rfl

/-- Coordinate reconstruction is an identity on all elements, not an assumption on units. -/
theorem mulChar_eq_prod_coordinates_general [Fintype ι]
    (η : MulChar (∀ i, A i) T) (x : ∀ i, A i) :
    η x = ∏ i, mulCharCoordinateGeneral η i (x i) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod η _ _
end Coordinates

section FiniteCRT
variable {ι F : Type*} [Fintype ι] [Field F] [Fintype F] {P : ι → F[X]}

/-- The actual character at one CRT factor, recovered from the given quotient character. -/
def polynomialLocalCharacter
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (χ : MulChar (F[X] ⧸ Ideal.span {∏ i, P i}) ℤ) (i : ι) :
    MulChar (F[X] ⧸ Ideal.span {P i}) ℤ :=
  mulCharCoordinateGeneral
    (mulCharDomainEquiv (polynomialQuotientFiniteCRT hP).toMulEquiv χ) i

omit [Fintype F] in
/-- Every residue, including nonunits, is reconstructed from the actual local characters. -/
theorem polynomialLocalCharacter_eval
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (χ : MulChar (F[X] ⧸ Ideal.span {∏ i, P i}) ℤ) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {∏ i, P i}) f) =
      ∏ i, polynomialLocalCharacter hP χ i (Ideal.Quotient.mk (Ideal.span {P i}) f) := by
  let η := mulCharDomainEquiv (polynomialQuotientFiniteCRT hP).toMulEquiv χ
  calc
    χ _ = η (polynomialQuotientFiniteCRT hP (Ideal.Quotient.mk _ f)) :=
      (mulCharDomainEquiv_apply_image _ χ _).symm
    _ = _ := by
      rw [polynomialQuotientFiniteCRT_mk, mulChar_eq_prod_coordinates_general]
      rfl

omit [Fintype F] in
/-- Quadraticity descends to each actual local character. -/
theorem polynomialLocalCharacter_isQuadratic
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    {χ : MulChar (F[X] ⧸ Ideal.span {∏ i, P i}) ℤ} (hχ : χ.IsQuadratic) (i : ι) :
    (polynomialLocalCharacter hP χ i).IsQuadratic := by
  intro x
  exact hχ _

/-- The Jacobi symbol multiplies over a finite family of monic moduli. -/
theorem jacobiSymbol_fintype_prod (hmonic : ∀ i, (P i).Monic) (f : F[X]) :
    jacobiSymbol (∏ i, P i) f = ∏ i, jacobiSymbol (P i) f := by
  have h (s : Finset ι) : jacobiSymbol (∏ i ∈ s, P i) f = ∏ i ∈ s, jacobiSymbol (P i) f := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        jacobiSymbol_mul_left (hmonic i) (Polynomial.monic_prod_of_monic _ _ (fun j _ => hmonic j)), ih]
  exact h Finset.univ

/-- Local nonprincipality identifies an arbitrary quadratic character with the full Jacobi
character. No factorization of the input character is assumed. -/
theorem finiteCRT_primitive_quadratic_eq_quotientJacobi
    (hF : ringChar F ≠ 2) (hmonic : ∀ i, (P i).Monic)
    (hirr : ∀ i, Irreducible (P i))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    {χ : MulChar (F[X] ⧸ Ideal.span {∏ i, P i}) ℤ} (hχ : χ.IsQuadratic)
    (hprimitive : ∀ i, polynomialLocalCharacter hP χ i ≠ 1) :
    χ = quotientJacobi (Polynomial.monic_prod_of_monic _ _ (fun i _ => hmonic i)) := by
  apply MulChar.ext'
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [polynomialLocalCharacter_eval hP, quotientJacobi_mk, jacobiSymbol_fintype_prod hmonic]
  apply Finset.prod_congr rfl
  intro i _
  rw [irreducible_quadratic_mulChar_eq_quotientJacobi hF (hmonic i) (hirr i)
    (polynomialLocalCharacter_isQuadratic hP hχ i) (hprimitive i)]
  rfl
end FiniteCRT

section Squarefree
open UniqueFactorizationMonoid
variable {F : Type*} [Field F] {E : F[X]}

/-- The index set consists of the actual distinct monic irreducible factors. -/
abbrev polynomialPrimeIndex (E : F[X]) := (normalizedFactors E).toFinset

/-- Every indexed factor is irreducible and monic. -/
theorem polynomialPrimeIndex_spec (hE : E.Monic) (i : polynomialPrimeIndex E) :
    Irreducible (i : F[X]) ∧ (i : F[X]).Monic := by
  have h := (Polynomial.mem_normalizedFactors_iff hE.ne_zero).mp
    (Multiset.mem_toFinset.mp i.property)
  exact ⟨h.1, h.2.1⟩

/-- Distinct actual prime factors are coprime. -/
theorem polynomialPrimeIndex_pairwise (hE : E.Monic) :
    Pairwise (fun i j : polynomialPrimeIndex E => IsCoprime (i : F[X]) (j : F[X])) := by
  intro i j hij
  rcases (polynomialPrimeIndex_spec hE i).1.isCoprime_or_dvd (j : F[X]) with h | h
  · exact h
  · apply (hij _).elim
    apply Subtype.ext
    exact Polynomial.eq_of_monic_of_associated
      (polynomialPrimeIndex_spec hE i).2 (polynomialPrimeIndex_spec hE j).2
      ((polynomialPrimeIndex_spec hE i).1.associated_of_dvd
        (polynomialPrimeIndex_spec hE j).1 h)

/-- Squarefreeness removes multiplicities from the actual factorization. -/
theorem polynomialPrimeIndex_prod (hE : E.Monic) (hs : Squarefree E) :
    (∏ i : polynomialPrimeIndex E, (i : F[X])) = E := by
  exact (Finset.prod_coe_sort (normalizedFactors E).toFinset id).trans
    (prod_distinct_normalizedFactors_of_squarefree hE hs)

/-- The actual CRT equivalence for a monic squarefree modulus. -/
def squarefreePrimeCRT (hE : E.Monic) (hs : Squarefree E) :
    (F[X] ⧸ Ideal.span {E}) ≃+*
      (∀ i : polynomialPrimeIndex E, F[X] ⧸ Ideal.span {(i : F[X])}) :=
  (Ideal.quotEquivOfEq (congrArg (fun Q : F[X] => Ideal.span {Q})
    (polynomialPrimeIndex_prod hE hs).symm)).trans
    (polynomialQuotientFiniteCRT (polynomialPrimeIndex_pairwise hE))

@[simp] theorem squarefreePrimeCRT_mk (hE : E.Monic) (hs : Squarefree E) (f : F[X]) :
    squarefreePrimeCRT hE hs (Ideal.Quotient.mk (Ideal.span {E}) f) =
      fun i : polynomialPrimeIndex E => Ideal.Quotient.mk (Ideal.span {(i : F[X])}) f := by
  simp only [squarefreePrimeCRT, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, polynomialQuotientFiniteCRT_mk]

/-- The actual local factor of the given character at an irreducible divisor. -/
def squarefreeLocalCharacter (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (i : polynomialPrimeIndex E) :
    MulChar (F[X] ⧸ Ideal.span {(i : F[X])}) ℤ :=
  mulCharCoordinateGeneral (mulCharDomainEquiv (squarefreePrimeCRT hE hs).toMulEquiv χ) i

/-- Primitivity here means nonprincipality at every actual irreducible CRT factor. -/
def SquarefreeQuotientPrimitive (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) : Prop :=
  ∀ i, squarefreeLocalCharacter hE hs χ i ≠ 1

/-- Reconstruction from actual local factors also covers zero divisors. -/
theorem squarefreeLocalCharacter_eval (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {E}) f) =
      ∏ i, squarefreeLocalCharacter hE hs χ i (Ideal.Quotient.mk (Ideal.span {(i : F[X])}) f) := by
  let η := mulCharDomainEquiv (squarefreePrimeCRT hE hs).toMulEquiv χ
  calc
    χ _ = η (squarefreePrimeCRT hE hs (Ideal.Quotient.mk _ f)) :=
      (mulCharDomainEquiv_apply_image _ χ _).symm
    _ = _ := by
      rw [squarefreePrimeCRT_mk, mulChar_eq_prod_coordinates_general]
      rfl

variable [Fintype F]

/-- Every primitive quadratic character of a squarefree quotient is the full Jacobi character.
This includes the empty prime support and arbitrary nonsplit irreducible factors. -/
theorem primitive_quadratic_eq_quotientJacobi (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (hprimitive : SquarefreeQuotientPrimitive hE hs χ) :
    χ = quotientJacobi hE := by
  apply MulChar.ext'
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [squarefreeLocalCharacter_eval hE hs, quotientJacobi_mk]
  have hj : jacobiSymbol E f = ∏ i : polynomialPrimeIndex E, jacobiSymbol (i : F[X]) f := by
    conv_lhs => rw [← polynomialPrimeIndex_prod hE hs]
    exact jacobiSymbol_fintype_prod (fun i => (polynomialPrimeIndex_spec hE i).2) f
  rw [hj]
  apply Finset.prod_congr rfl
  intro i _
  have hiq : (squarefreeLocalCharacter hE hs χ i).IsQuadratic := fun x => hχ _
  rw [irreducible_quadratic_mulChar_eq_quotientJacobi hF
    (polynomialPrimeIndex_spec hE i).2 (polynomialPrimeIndex_spec hE i).1 hiq (hprimitive i)]
  rfl

/-- The exact resultant realization, with denominator first and no change of sign or shift. -/
theorem primitive_quadratic_apply_add_eq_resultant (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) (hprimitive : SquarefreeQuotientPrimitive hE hs χ) (a s : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {E}) (a+s)) = quadraticChar F (E.resultant (a+s)) := by
  rw [primitive_quadratic_eq_quotientJacobi hF hE hs hχ hprimitive]
  rfl

/-- The Jacobi character's actual local components are the prime Jacobi characters. -/
theorem squarefreeLocalCharacter_quotientJacobi (hE : E.Monic) (hs : Squarefree E)
    (i : polynomialPrimeIndex E) :
    squarefreeLocalCharacter hE hs (quotientJacobi hE) i =
      quotientJacobi (polynomialPrimeIndex_spec hE i).2 := by
  have htransport : mulCharDomainEquiv (squarefreePrimeCRT hE hs).toMulEquiv
      (quotientJacobi hE) = mulCharPi
        (fun j : polynomialPrimeIndex E => quotientJacobi (polynomialPrimeIndex_spec hE j).2) := by
    apply MulChar.ext'
    intro y
    obtain ⟨x, rfl⟩ := (squarefreePrimeCRT hE hs).surjective y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change quotientJacobi hE ((squarefreePrimeCRT hE hs).symm
      (squarefreePrimeCRT hE hs (Ideal.Quotient.mk _ f))) = _
    rw [RingEquiv.symm_apply_apply, squarefreePrimeCRT_mk, mulCharPi_apply, quotientJacobi_mk]
    change jacobiSymbol E f = ∏ j : polynomialPrimeIndex E, jacobiSymbol (j : F[X]) f
    conv_lhs => rw [← polynomialPrimeIndex_prod hE hs]
    exact jacobiSymbol_fintype_prod (fun j => (polynomialPrimeIndex_spec hE j).2) f
  apply MulChar.ext'
  intro x
  change mulCharDomainEquiv (squarefreePrimeCRT hE hs).toMulEquiv
    (quotientJacobi hE) (Pi.mulSingle i x) = _
  rw [htransport, mulCharPi_apply_single]

/-- The full squarefree Jacobi character has no principal irreducible local factor. -/
theorem quotientJacobi_squarefree_primitive (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) :
    SquarefreeQuotientPrimitive hE hs (quotientJacobi hE) := by
  intro i
  rw [squarefreeLocalCharacter_quotientJacobi]
  exact quotientJacobi_ne_one_of_irreducible hF
    (polynomialPrimeIndex_spec hE i).2 (polynomialPrimeIndex_spec hE i).1

/-- For quadratic characters, actual local primitivity is exactly equality to full Jacobi. -/
theorem squarefree_primitive_iff_eq_quotientJacobi (hF : ringChar F ≠ 2)
    (hE : E.Monic) (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ}
    (hχ : χ.IsQuadratic) : SquarefreeQuotientPrimitive hE hs χ ↔ χ = quotientJacobi hE := by
  constructor
  · exact primitive_quadratic_eq_quotientJacobi hF hE hs hχ
  · rintro rfl
    exact quotientJacobi_squarefree_primitive hF hE hs
end Squarefree

/-- At two coprime irreducible factors, one active and one principal local character give
an actual nonprincipal quadratic character unequal to the full Jacobi character. -/
theorem exists_imprimitive_quadratic_ne_quotientJacobi
    {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {M N : F[X]} (hM : M.Monic) (hN : N.Monic) (hIM : Irreducible M)
    (hIN : Irreducible N) (hcop : IsCoprime M N) :
    ∃ χ : MulChar (F[X] ⧸ Ideal.span {M*N}) ℤ,
      χ.IsQuadratic ∧ χ ≠ 1 ∧ χ ≠ quotientJacobi (hM.mul hN) ∧
      (polynomialCharacterCRT hcop χ).1 = quotientJacobi hM ∧
      (polynomialCharacterCRT hcop χ).2 = 1 := by
  let χ := (polynomialCharacterCRT hcop).symm (quotientJacobi hM, 1)
  have hcrt : polynomialCharacterCRT hcop χ = (quotientJacobi hM, 1) :=
    (polynomialCharacterCRT hcop).apply_symm_apply _
  refine ⟨χ, ?_, ?_, ?_, congrArg Prod.fst hcrt, congrArg Prod.snd hcrt⟩
  · rw [polynomialCharacterCRT_isQuadratic_iff hcop, hcrt]
    exact ⟨quotientJacobi_isQuadratic hM, MulChar.isQuadratic_iff_sq_eq_one.mpr (one_pow 2)⟩
  · intro heq
    have h := congrArg (fun η => (polynomialCharacterCRT hcop η).1) heq
    rw [hcrt, map_one] at h
    exact quotientJacobi_ne_one_of_irreducible hF hM hIM h
  · intro heq
    have h := congrArg (fun η => (polynomialCharacterCRT hcop η).2) heq
    rw [hcrt, quotientJacobi_crt hM hN hcop] at h
    exact quotientJacobi_ne_one_of_irreducible hF hN hIN h.symm

end
end ChowlaAndTwinPrimeOverFqT
