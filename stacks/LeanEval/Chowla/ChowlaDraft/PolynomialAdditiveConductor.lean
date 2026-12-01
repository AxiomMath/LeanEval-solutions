module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AdditiveCharacterConductor
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterCRT
public import LeanEval.Chowla.ChowlaDraft.PolynomialRadical
public import LeanEval.Chowla.ChowlaDraft.SquarefreeFrobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Polynomial additive conductors, including their quotient factorization and
minimality. Squarefree moduli admit primitive base characters by finite CRT. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

noncomputable section

variable {F : Type*} [Field F]

/-- The monic conductor of a scalar shift of a primitive residue character. -/
def polynomialAdditiveConductor (M c : F[X]) : F[X] := M / gcd M c

/-- The conductor always divides its original modulus. -/
theorem polynomialAdditiveConductor_dvd (M c : F[X]) :
    polynomialAdditiveConductor M c ∣ M :=
  EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left M c)

/-- Monic moduli have monic additive conductors. -/
theorem monic_polynomialAdditiveConductor {M : F[X]} (hM : M.Monic) (c : F[X]) :
    (polynomialAdditiveConductor M c).Monic := monic_div_gcd hM

/-- Exact cancellation of the scalar describes the conductor ideal. -/
theorem polynomialAdditiveConductor_dvd_iff {M : F[X]} (hM : M ≠ 0) (c f : F[X]) :
    polynomialAdditiveConductor M c ∣ f ↔ M ∣ c * f := by
  constructor
  · intro hf
    have hprod : gcd M c * polynomialAdditiveConductor M c = M :=
      EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hM) (gcd_dvd_left M c)
    rw [← hprod]
    exact mul_dvd_mul (gcd_dvd_right M c) hf
  · exact div_gcd_dvd_of_dvd_mul hM

/-- Evaluation of a scaled character descends to its smaller conductor quotient. -/
def polynomialConductorValue {M : F[X]} (hM : M ≠ 0)
    (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) (c : F[X]) :
    (F[X] ⧸ Ideal.span {polynomialAdditiveConductor M c}) → ℂ :=
  Quotient.lift (fun f => ψ (Ideal.Quotient.mk (Ideal.span {M}) (c * f))) (by
    intro f g hfg
    apply congrArg ψ
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [← mul_sub]
    exact (polynomialAdditiveConductor_dvd_iff hM c (f-g)).mp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hfg))))

@[simp] theorem polynomialConductorValue_mk {M : F[X]} (hM : M ≠ 0)
    (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) (c f : F[X]) :
    polynomialConductorValue hM ψ c
      (Ideal.Quotient.mk (Ideal.span {polynomialAdditiveConductor M c}) f) =
      ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*f)) := rfl

/-- The scalar-shifted character on the conductor quotient. -/
def polynomialConductorChar {M : F[X]} (hM : M ≠ 0)
    (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) (c : F[X]) :
    AddChar (F[X] ⧸ Ideal.span {polynomialAdditiveConductor M c}) ℂ :=
  ⟨polynomialConductorValue hM ψ c, by
    change ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*0)) = 1
    simp,
  by
    intro x y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*(f+g))) =
      ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*f)) *
        ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*g))
    rw [mul_add, map_add, AddChar.map_add_eq_mul]⟩

/-- Exact quotient factorization at polynomial representatives. -/
@[simp] theorem polynomialConductorChar_mk {M : F[X]} (hM : M ≠ 0)
    (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) (c f : F[X]) :
    polynomialConductorChar hM ψ c
      (Ideal.Quotient.mk (Ideal.span {polynomialAdditiveConductor M c}) f) =
      ψ (Ideal.Quotient.mk (Ideal.span {M}) (c*f)) := rfl

/-- An ideal annihilates the scaled phase exactly when its generator is divisible
by the conductor. This is the conductor's minimality property. -/
theorem polynomialAdditiveConductor_minimal {M : F[X]} (hM : M ≠ 0)
    {ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ} (hψ : ψ.IsPrimitive) (c E : F[X]) :
    (∀ f : F[X], ψ (Ideal.Quotient.mk (Ideal.span {M}) (c * (E*f))) = 1) ↔
      polynomialAdditiveConductor M c ∣ E := by
  constructor
  · intro h
    have hs : ψ.mulShift (Ideal.Quotient.mk (Ideal.span {M}) (c*E)) = 0 := by
      ext x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa only [AddChar.mulShift_apply, ← map_mul, mul_assoc, AddChar.zero_apply] using h f
    exact (polynomialAdditiveConductor_dvd_iff hM c E).mpr
      ((Ideal.Quotient.eq_zero_iff_dvd M (c*E)).mp
        ((primitive_addChar_shift_eq_zero_iff hψ _).mp hs))
  · intro h f
    have hz := (Ideal.Quotient.eq_zero_iff_dvd M (c*(E*f))).mpr
      ((polynomialAdditiveConductor_dvd_iff hM c (E*f)).mp (h.trans (dvd_mul_right E f)))
    rw [hz, AddChar.map_zero_eq_one]

/-- Removing the scalar's gcd leaves a primitive character on its conductor. -/
theorem polynomialConductorChar_isPrimitive {M : F[X]} (hM : M ≠ 0)
    {ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ} (hψ : ψ.IsPrimitive) (c : F[X]) :
    (polynomialConductorChar hM ψ c).IsPrimitive := by
  intro a ha hs
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hd : polynomialAdditiveConductor M c ∣ f :=
    (polynomialAdditiveConductor_minimal hM hψ c f).mp (by
      intro g
      have hx := congrArg (fun η : AddChar
        (F[X] ⧸ Ideal.span {polynomialAdditiveConductor M c}) ℂ =>
          η (Ideal.Quotient.mk (Ideal.span {polynomialAdditiveConductor M c}) g)) hs
      simpa only [AddChar.mulShift_apply, ← map_mul, polynomialConductorChar_mk,
        AddChar.one_apply] using hx)
  exact ha ((Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hd)

/-- For squarefree moduli, the active primes are exactly those not dividing the scalar. -/
theorem prime_dvd_polynomialAdditiveConductor_iff {M P : F[X]} (hM : M ≠ 0)
    (hsM : Squarefree M) (hP : Prime P) (c : F[X]) :
    P ∣ polynomialAdditiveConductor M c ↔ P ∣ M ∧ ¬ P ∣ c := by
  constructor
  · intro h
    refine ⟨h.trans (polynomialAdditiveConductor_dvd M c), ?_⟩
    intro hc
    exact hP.not_isUnit ((isCoprime_div_gcd_of_squarefree hM hsM).isRelPrime h hc)
  · rintro ⟨hPM, hPc⟩
    have hprod : gcd M c * polynomialAdditiveConductor M c = M :=
      EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hM) (gcd_dvd_left M c)
    rw [← hprod] at hPM
    exact (hP.dvd_mul.mp hPM).resolve_left (fun h => hPc (h.trans (gcd_dvd_right M c)))

/-- A monic squarefree polynomial is the product of its distinct normalized primes. -/
theorem squarefree_monic_prod_factorSet {M : F[X]} (hM : M.Monic) (hsM : Squarefree M) :
    (∏ P ∈ (normalizedFactors M).toFinset, P) = M := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hM.ne_zero).mp hsM),
    prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]

/-- The explicit active-prime product equals the monic gcd-complement conductor. -/
theorem polynomialAdditiveConductor_eq_active_prod {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (c : F[X]) :
    polynomialAdditiveConductor M c =
      ∏ P ∈ (normalizedFactors M).toFinset.filter (fun P => ¬ P ∣ c), P := by
  have hD := monic_polynomialAdditiveConductor hM c
  have hsD : Squarefree (polynomialAdditiveConductor M c) := squarefree_div_gcd hsM
  rw [← squarefree_monic_prod_factorSet hD hsD]
  apply Finset.prod_congr
  · ext P
    simp only [Multiset.mem_toFinset, Finset.mem_filter,
      Polynomial.mem_normalizedFactors_iff hD.ne_zero,
      Polynomial.mem_normalizedFactors_iff hM.ne_zero]
    constructor
    · rintro ⟨hP, hmon, hPD⟩
      obtain ⟨hPM, hPc⟩ := (prime_dvd_polynomialAdditiveConductor_iff
        hM.ne_zero hsM hP.prime c).mp hPD
      exact ⟨⟨hP, hmon, hPM⟩, hPc⟩
    · rintro ⟨⟨hP, hmon, hPM⟩, hPc⟩
      exact ⟨hP, hmon, (prime_dvd_polynomialAdditiveConductor_iff
        hM.ne_zero hsM hP.prime c).mpr ⟨hPM, hPc⟩⟩
  · intro P _
    rfl

/-- The finite index of distinct normalized prime factors. -/
abbrev polynomialPrimeFactor (M : F[X]) :=
  {P : F[X] // P ∈ (normalizedFactors M).toFinset}

/-- The factors indexing the squarefree CRT are irreducible. -/
theorem polynomialPrimeFactor_irreducible (M : F[X]) (P : polynomialPrimeFactor M) :
    Irreducible (P : F[X]) :=
  irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp P.property)

/-- The factors indexing the squarefree CRT are monic. -/
theorem polynomialPrimeFactor_monic {M : F[X]} (hM : M ≠ 0)
    (P : polynomialPrimeFactor M) : (P : F[X]).Monic :=
  ((Polynomial.mem_normalizedFactors_iff hM).mp
    (Multiset.mem_toFinset.mp P.property)).2.1

/-- Distinct normalized irreducible factors are coprime. -/
theorem polynomialPrimeFactor_pairwise {M : F[X]} (hM : M ≠ 0) :
    Pairwise (fun P Q : polynomialPrimeFactor M => IsCoprime (P : F[X]) (Q : F[X])) := by
  intro P Q hPQ
  apply IsRelPrime.isCoprime
  apply (polynomialPrimeFactor_irreducible M P).isRelPrime_iff_not_dvd.mpr
  intro hd
  apply hPQ
  apply Subtype.ext
  exact Polynomial.eq_of_monic_of_associated
    (polynomialPrimeFactor_monic hM P) (polynomialPrimeFactor_monic hM Q)
    ((polynomialPrimeFactor_irreducible M P).associated_of_dvd
      (polynomialPrimeFactor_irreducible M Q) hd)

/-- The factor-indexed product is exactly a monic squarefree modulus. -/
theorem polynomialPrimeFactor_prod {M : F[X]} (hM : M.Monic) (hsM : Squarefree M) :
    (∏ P : polynomialPrimeFactor M, (P : F[X])) = M := by
  exact (Finset.prod_attach (normalizedFactors M).toFinset id).trans
    (squarefree_monic_prod_factorSet hM hsM)

/-- Squarefree CRT on the actual modulus, including M=1 and the empty product. -/
def squarefreePolynomialCRT {M : F[X]} (hM : M.Monic) (hsM : Squarefree M) :
    (F[X] ⧸ Ideal.span {M}) ≃+*
      (∀ P : polynomialPrimeFactor M, F[X] ⧸ Ideal.span {(P : F[X])}) :=
  (Ideal.quotEquivOfEq (congrArg (fun f : F[X] => Ideal.span {f})
    (polynomialPrimeFactor_prod hM hsM).symm)).trans
      (polynomialQuotientFiniteCRT (polynomialPrimeFactor_pairwise hM.ne_zero))

@[simp] theorem squarefreePolynomialCRT_mk {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) (f : F[X]) :
    squarefreePolynomialCRT hM hsM (Ideal.Quotient.mk (Ideal.span {M}) f) =
      fun P : polynomialPrimeFactor M => Ideal.Quotient.mk (Ideal.span {(P : F[X])}) f := by
  simp only [squarefreePolynomialCRT, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, polynomialQuotientFiniteCRT_mk]

/-- Every finite-field squarefree residue ring admits a primitive character. -/
theorem exists_primitive_squarefree_addChar [Finite F] {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) :
    ∃ ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ, ψ.IsPrimitive := by
  let : ∀ P : polynomialPrimeFactor M, Fact (Irreducible (P : F[X])) :=
    fun P => ⟨polynomialPrimeFactor_irreducible M P⟩
  let K (P : polynomialPrimeFactor M) := AdjoinRoot (P : F[X])
  let : ∀ P, Field (K P) := fun P => AdjoinRoot.instField
  let : ∀ P, Finite (K P) := fun P =>
    finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible M P).ne_zero
  have hex (P : polynomialPrimeFactor M) : ∃ χ : AddChar (K P) ℂ, χ ≠ 0 := by
    obtain ⟨χ, hχ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : K P))).mpr one_ne_zero
    exact ⟨χ, fun hz => hχ (by rw [hz]; rfl)⟩
  choose χ hχ using hex
  let e := squarefreePolynomialCRT hM hsM
  exact ⟨(addCharPi χ).compAddMonoidHom e.toAddMonoidHom,
    (addChar_ringEquiv_isPrimitive_iff e (addCharPi χ)).mpr (addCharPi_primitive χ hχ)⟩

/-- In CRT coordinates, a scalar-shifted primitive character is inactive at P
exactly when P divides the polynomial scalar representative. -/
theorem squarefree_addChar_local_scalar_eq_zero_iff {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M)
    {ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ} (hψ : ψ.IsPrimitive)
    (c : F[X]) (P : polynomialPrimeFactor M) :
    addCharPiLocal ((ψ.mulShift (Ideal.Quotient.mk (Ideal.span {M}) c)).compAddMonoidHom
      (squarefreePolynomialCRT hM hsM).symm.toAddMonoidHom) P = 0 ↔ (P : F[X]) ∣ c := by
  let e := squarefreePolynomialCRT hM hsM
  let χ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have hχ : χ.IsPrimitive := (addChar_ringEquiv_isPrimitive_iff e.symm ψ).mpr hψ
  have hlocal : (addCharPiLocal χ P).IsPrimitive :=
    (addChar_isPrimitive_iff_local χ).mp hχ P
  have he : (ψ.mulShift (Ideal.Quotient.mk (Ideal.span {M}) c)).compAddMonoidHom
      e.symm.toAddMonoidHom = χ.mulShift (e (Ideal.Quotient.mk (Ideal.span {M}) c)) := by
    ext x
    change ψ (Ideal.Quotient.mk (Ideal.span {M}) c * e.symm x) =
      ψ (e.symm (e (Ideal.Quotient.mk (Ideal.span {M}) c) * x))
    rw [map_mul e.symm, e.symm_apply_apply]
  rw [he, addCharPiLocal_mulShift, primitive_addChar_shift_eq_zero_iff hlocal]
  simp only [e, squarefreePolynomialCRT_mk, Ideal.Quotient.eq_zero_iff_dvd]

/-- The actual local-character conductor, independent of any chosen primitive base. -/
def squarefreeAdditiveCharConductor {M : F[X]} (hM : M.Monic) (hsM : Squarefree M)
    (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) : F[X] :=
  ∏ P ∈ additiveCharSupport (ψ.compAddMonoidHom
    (squarefreePolynomialCRT hM hsM).symm.toAddMonoidHom), (P : F[X])

/-- The active-prime conductor is precisely M/gcd(M,c) for a primitive-base scalar. -/
theorem squarefreeAdditiveCharConductor_scalar {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) {ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ}
    (hψ : ψ.IsPrimitive) (c : F[X]) :
    squarefreeAdditiveCharConductor hM hsM
      (ψ.mulShift (Ideal.Quotient.mk (Ideal.span {M}) c)) = polynomialAdditiveConductor M c := by
  rw [squarefreeAdditiveCharConductor, additiveCharSupport, Finset.prod_filter,
    polynomialAdditiveConductor_eq_active_prod hM hsM, Finset.prod_filter]
  calc
    _ = ∏ P : polynomialPrimeFactor M, if ¬ (P : F[X]) ∣ c then (P : F[X]) else 1 := by
      apply Finset.prod_congr rfl
      intro P _
      exact ite_cond_congr (propext (not_congr
        (squarefree_addChar_local_scalar_eq_zero_iff hM hsM hψ c P)))
    _ = _ := (Finset.prod_subtype (normalizedFactors M).toFinset (fun P => Iff.rfl)
      (fun P => if ¬ P ∣ c then P else 1)).symm

/-- Every character on a squarefree residue ring has a primitive base and a
polynomial scalar, and its actual conductor is the monic gcd complement. -/
theorem exists_squarefree_addChar_scalar_conductor [Finite F] {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (χ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) :
    ∃ (ψ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) (c : F[X]),
      ψ.IsPrimitive ∧ ψ.mulShift (Ideal.Quotient.mk (Ideal.span {M}) c) = χ ∧
      squarefreeAdditiveCharConductor hM hsM χ = M / gcd M c := by
  obtain ⟨ψ, hψ⟩ := exists_primitive_squarefree_addChar hM hsM
  let := finite_quotient_span_polynomial hM.ne_zero
  let := Fintype.ofFinite (F[X] ⧸ Ideal.span {M})
  obtain ⟨a, ha, _⟩ := existsUnique_primitive_addChar_scalar hψ χ
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨ψ, c, hψ, ha, ha ▸ squarefreeAdditiveCharConductor_scalar hM hsM hψ c⟩

/-- The trivial character has unit conductor and no active prime factors. -/
@[simp] theorem squarefreeAdditiveCharConductor_zero {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) : squarefreeAdditiveCharConductor hM hsM 0 = 1 := by
  unfold squarefreeAdditiveCharConductor
  have hzero : (0 : AddChar (F[X] ⧸ Ideal.span {M}) ℂ).compAddMonoidHom
      (squarefreePolynomialCRT hM hsM).symm.toAddMonoidHom = 0 := by
    ext x
    rfl
  rw [hzero, additiveCharSupport_zero, Finset.prod_empty]

/-- The actual conductor is a monic squarefree divisor of the modulus. -/
theorem squarefreeAdditiveCharConductor_properties [Finite F] {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (χ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) :
    (squarefreeAdditiveCharConductor hM hsM χ).Monic ∧
      squarefreeAdditiveCharConductor hM hsM χ ∣ M ∧
      Squarefree (squarefreeAdditiveCharConductor hM hsM χ) := by
  obtain ⟨ψ, c, hψ, hχ, hD⟩ := exists_squarefree_addChar_scalar_conductor hM hsM χ
  rw [hD]
  exact ⟨monic_polynomialAdditiveConductor hM c,
    polynomialAdditiveConductor_dvd M c, squarefree_div_gcd hsM⟩

/-- Intrinsic conductor minimality: an ideal is in the character kernel precisely
when its generator is divisible by the active-prime conductor. -/
theorem squarefreeAdditiveCharConductor_minimal [Finite F] {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (χ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ)
    (E : F[X]) :
    (∀ f : F[X], χ (Ideal.Quotient.mk (Ideal.span {M}) (E*f)) = 1) ↔
      squarefreeAdditiveCharConductor hM hsM χ ∣ E := by
  obtain ⟨ψ, c, hψ, hχ, hD⟩ := exists_squarefree_addChar_scalar_conductor hM hsM χ
  change squarefreeAdditiveCharConductor hM hsM χ = polynomialAdditiveConductor M c at hD
  rw [hD, ← hχ]
  simpa only [AddChar.mulShift_apply, ← map_mul] using
    polynomialAdditiveConductor_minimal hM.ne_zero hψ c E

/-- Every character factors through a primitive character of its actual conductor. -/
theorem exists_primitive_squarefree_conductor_factor [Finite F] {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (χ : AddChar (F[X] ⧸ Ideal.span {M}) ℂ) :
    ∃ η : AddChar (F[X] ⧸ Ideal.span {squarefreeAdditiveCharConductor hM hsM χ}) ℂ,
      η.IsPrimitive ∧ ∀ f : F[X],
        η (Ideal.Quotient.mk (Ideal.span {squarefreeAdditiveCharConductor hM hsM χ}) f) =
          χ (Ideal.Quotient.mk (Ideal.span {M}) f) := by
  obtain ⟨ψ, c, hψ, hχ, hD⟩ := exists_squarefree_addChar_scalar_conductor hM hsM χ
  change squarefreeAdditiveCharConductor hM hsM χ = polynomialAdditiveConductor M c at hD
  rw [hD]
  refine ⟨polynomialConductorChar hM.ne_zero ψ c,
    polynomialConductorChar_isPrimitive hM.ne_zero hψ c, ?_⟩
  intro f
  rw [polynomialConductorChar_mk, ← hχ]
  simp only [AddChar.mulShift_apply, map_mul]

end
end ChowlaAndTwinPrimeOverFqT
