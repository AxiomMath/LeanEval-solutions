module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.OddRadical
public import LeanEval.Chowla.ChowlaDraft.PolynomialRadical
public import LeanEval.Chowla.ChowlaDraft.QuotientJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Jacobi symbol modulo the radical

The Jacobi symbol with monic denominator `D` depends only on `f` modulo the radical of `D` up to the vanishing pattern, giving a character `radicalJacobi` of `F[X] ⧸ (rad D)`; includes its product formula over irreducible factors.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {D : F[X]}

/-- Jacobi symbols multiply over a multiset of monic denominator factors. -/
theorem jacobiSymbol_multiset_prod (s : Multiset F[X])
    (hs : ∀ P ∈ s, P.Monic) (f : F[X]) :
    jacobiSymbol s.prod f = (s.map (fun P ↦ jacobiSymbol P f)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons P s ih =>
    have hP : P.Monic := hs P (by simp)
    have hs' : ∀ Q ∈ s, Q.Monic := fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
    have hprod : s.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic s id hs'
    simpa [jacobiSymbol_mul_left hP hprod] using congrArg (fun z ↦ jacobiSymbol P f * z) (ih hs')

/-- Jacobi symbols factor over the distinct normalized primes with their multiplicities. -/
theorem jacobiSymbol_eq_prod_normalizedFactors (hD : D.Monic) (f : F[X]) :
    jacobiSymbol D f = ∏ P ∈ (normalizedFactors D).toFinset,
      jacobiSymbol P f ^ (normalizedFactors D).count P := by
  have hs : ∀ P ∈ normalizedFactors D, P.Monic := fun P hP ↦
    ((Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp hP).2.1
  have hprod : (normalizedFactors D).prod = D :=
    (prod_normalizedFactors_eq hD.ne_zero).trans hD.normalize_eq_self
  rw [← Finset.prod_multiset_map_count, ← jacobiSymbol_multiset_prod _ hs, hprod]

omit [Fintype F] in
/-- Coprimality with a monic polynomial depends only on its full prime support. -/
theorem isCoprime_polynomialRadical_iff (hD : D.Monic) (f : F[X]) :
    IsCoprime (polynomialRadical D) f ↔ IsCoprime D f := by
  have hprod : (∏ P ∈ (normalizedFactors D).toFinset,
      P ^ (normalizedFactors D).count P) = D := by
    rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hD.ne_zero, hD.normalize_eq_self]
  constructor
  · intro h
    rw [← hprod]
    apply IsCoprime.prod_left
    intro P hP
    exact ((IsCoprime.prod_left_iff.mp h) P hP).pow_left
  · intro h
    rw [← hprod] at h
    apply IsCoprime.prod_left
    intro P hP
    have hp := (IsCoprime.prod_left_iff.mp h) P hP
    exact (IsCoprime.pow_left_iff
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP))).mp hp

/-- The Jacobi symbol vanishes precisely when the numerator is not coprime to the radical. -/
theorem jacobiSymbol_eq_zero_iff_radical (hD : D.Monic) (f : F[X]) :
    jacobiSymbol D f = 0 ↔ ¬ IsCoprime (polynomialRadical D) f := by
  rw [jacobiSymbol_eq_zero_iff hD, isCoprime_polynomialRadical_iff hD]

/-- Congruence modulo the squarefree radical preserves the full Jacobi symbol. -/
theorem jacobiSymbol_eq_of_radical_dvd_sub (hD : D.Monic) {f g : F[X]}
    (h : polynomialRadical D ∣ f - g) : jacobiSymbol D f = jacobiSymbol D g := by
  rw [jacobiSymbol_eq_prod_normalizedFactors hD, jacobiSymbol_eq_prod_normalizedFactors hD]
  apply Finset.prod_congr rfl
  intro P hP
  have hPm : P.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1
  have hPd : P ∣ polynomialRadical D := Finset.dvd_prod_of_mem id hP
  rw [jacobiSymbol_eq_of_dvd_sub hPm (hPd.trans h)]

/-- The full Jacobi symbol viewed on the quotient by its squarefree radical. -/
noncomputable def radicalJacobiValue (hD : D.Monic) :
    (F[X] ⧸ Ideal.span {polynomialRadical D}) → ℤ :=
  Quotient.lift (jacobiSymbol D) (by
    intro f g h
    apply jacobiSymbol_eq_of_radical_dvd_sub hD
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound h)))

/-- The value of `radicalJacobiValue` on a class modulo the radical is the Jacobi symbol of any representative. -/
@[simp] theorem radicalJacobiValue_mk (hD : D.Monic) (f : F[X]) :
    radicalJacobiValue hD (Ideal.Quotient.mk (Ideal.span {polynomialRadical D}) f) =
      jacobiSymbol D f := rfl

/-- The Jacobi character on the squarefree radical retains the original multiplicity parity. -/
noncomputable def radicalJacobi (hD : D.Monic) :
    MulChar (F[X] ⧸ Ideal.span {polynomialRadical D}) ℤ where
  toMonoidHom :=
    { toFun := radicalJacobiValue hD
      map_one' := jacobiSymbol_one_right D
      map_mul' := by
        intro x y
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact jacobiSymbol_mul hD f g }
  map_nonunit' := by
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (jacobiSymbol_eq_zero_iff_radical hD f).mpr
    exact fun h ↦ hx ((isUnit_mk_iff_isCoprime (monic_polynomialRadical D) f).mpr h)

/-- The character `radicalJacobi` evaluates on a class to the Jacobi symbol of any representative. -/
@[simp] theorem radicalJacobi_mk (hD : D.Monic) (f : F[X]) :
    radicalJacobi hD (Ideal.Quotient.mk (Ideal.span {polynomialRadical D}) f) =
      jacobiSymbol D f := rfl

/-- The radical character is quadratic. -/
theorem radicalJacobi_isQuadratic (hD : D.Monic) : (radicalJacobi hD).IsQuadratic := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact jacobiSymbol_trichotomy D f

/-- If every prime multiplicity is even, the radical character is principal. -/
theorem radicalJacobi_eq_one_of_oddRadical_eq_one (hD : D.Monic)
    (hodd : oddRadical D = 1) : radicalJacobi hD = 1 := by
  have hDs : D = squarePart D ^ 2 := by
    simpa [hD.leadingCoeff, hodd] using eq_C_leadingCoeff_mul_oddRadical_mul_squarePart_sq D
  apply MulChar.ext
  intro u
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
    (u : F[X] ⧸ Ideal.span {polynomialRadical D})
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {polynomialRadical D}) f) :=
    hf.symm ▸ u.isUnit
  have hcop : IsCoprime D f := (isCoprime_polynomialRadical_iff hD f).mp
    ((isUnit_mk_iff_isCoprime (monic_polynomialRadical D) f).mp hu)
  have hcopB : IsCoprime (squarePart D) f :=
    (IsCoprime.pow_left_iff (by decide : 0 < 2)).mp (hDs ▸ hcop)
  rw [← hf, radicalJacobi_mk, MulChar.one_apply hu]
  calc
    jacobiSymbol D f = jacobiSymbol (squarePart D ^ 2) f :=
      congrArg (fun A ↦ jacobiSymbol A f) hDs
    _ = jacobiSymbol (squarePart D) f ^ 2 := by
      rw [pow_two, jacobiSymbol_mul_left (monic_squarePart D) (monic_squarePart D), pow_two]
    _ = 1 := jacobiSymbol_sq_eq_one hcopB

/-- The unit denominator gives the principal radical character. -/
@[simp] theorem radicalJacobi_one : radicalJacobi (F := F) Polynomial.monic_one = 1 := by
  apply radicalJacobi_eq_one_of_oddRadical_eq_one
  simp [oddRadical, oddFactorSet]

end ChowlaAndTwinPrimeOverFqT
