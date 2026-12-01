import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.PolynomialAdditiveConductor
import LeanEval.Chowla.ChowlaDraft.PolynomialMultiplicativeFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Exact reciprocal phase descent, retaining the original modulus unit support. -/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
noncomputable section

/-- Ring homomorphisms commute with the total inverse on units. -/
theorem ringHom_map_inverse_of_isUnit {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) {x : R} (hx : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm

variable {F : Type*} [Field F]

/-- The quotient map from a modulus to any divisor modulus. -/
def polynomialQuotientDivisorMap {M C : F[X]} (hCM : C ∣ M) :
    AdjoinRoot M →+* AdjoinRoot C :=
  Ideal.Quotient.factor (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hCM)))

/-- The divisor quotient map sends the class of `f` modulo `M` to the class of `f` modulo `C`. -/
@[simp] theorem polynomialQuotientDivisorMap_mk {M C : F[X]} (hCM : C ∣ M) (f : F[X]) :
    polynomialQuotientDivisorMap hCM (AdjoinRoot.mk M f) = AdjoinRoot.mk C f := rfl

/-- Equality on polynomial representatives extends to every quotient element. -/
theorem addChar_divisor_factor_apply {M C : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    (x : AdjoinRoot M) : η (polynomialQuotientDivisorMap hCM x) = ψ x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  exact hη f

/-- The same factorization holds on inverse unit residues. -/
theorem addChar_divisor_factor_inverse {M C : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    {x : AdjoinRoot M} (hx : IsUnit x) :
    η (Ring.inverse (polynomialQuotientDivisorMap hCM x)) = ψ (Ring.inverse x) := by
  rw [← ringHom_map_inverse_of_isUnit _ hx]
  exact addChar_divisor_factor_apply hCM hη _

/-- Unit products descend without any change to either factor's support. -/
theorem addChar_divisor_factor_inverse_mul {M C : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    {x y : AdjoinRoot M} (hx : IsUnit x) (hy : IsUnit y) :
    η (Ring.inverse (polynomialQuotientDivisorMap hCM x) *
      Ring.inverse (polynomialQuotientDivisorMap hCM y)) =
      ψ (Ring.inverse x * Ring.inverse y) := by
  rw [← ringHom_map_inverse_of_isUnit _ hx, ← ringHom_map_inverse_of_isUnit _ hy,
    ← map_mul]
  exact addChar_divisor_factor_apply hCM hη _

/-- Reciprocal polynomial phases agree on the original modulus's unit support. -/
theorem addChar_divisor_factor_reciprocal {M C f : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    (hf : IsCoprime f M) :
    η (Ring.inverse (AdjoinRoot.mk C f)) = ψ (Ring.inverse (AdjoinRoot.mk M f)) :=
  addChar_divisor_factor_inverse hCM hη
    (polynomial_isUnit_mk_of_coprime_divisor (dvd_refl M) hf)

/-- Two polynomial factors retain their original modulus unit restrictions. -/
theorem addChar_divisor_factor_reciprocal_mul {M C f g : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    (hf : IsCoprime f M) (hg : IsCoprime g M) :
    η (Ring.inverse (AdjoinRoot.mk C f) * Ring.inverse (AdjoinRoot.mk C g)) =
      ψ (Ring.inverse (AdjoinRoot.mk M f) * Ring.inverse (AdjoinRoot.mk M g)) :=
  addChar_divisor_factor_inverse_mul hCM hη
    (polynomial_isUnit_mk_of_coprime_divisor (dvd_refl M) hf)
    (polynomial_isUnit_mk_of_coprime_divisor (dvd_refl M) hg)

/-- A prime factor of a divisor is the same polynomial prime factor of the original modulus. -/
def polynomialPrimeFactorOfDvd {M C : F[X]} (hM : M ≠ 0) (hCM : C ∣ M)
    (P : polynomialPrimeFactor C) : polynomialPrimeFactor M :=
  ⟨P.val, Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hM).mpr
    ⟨polynomialPrimeFactor_irreducible C P,
      polynomialPrimeFactor_monic (ne_zero_of_dvd_ne_zero hM hCM) P,
      (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp P.property)).trans hCM⟩)⟩

/-- The underlying polynomial of the transported prime factor is unchanged. -/
@[simp] theorem polynomialPrimeFactorOfDvd_coe {M C : F[X]} (hM : M ≠ 0) (hCM : C ∣ M)
    (P : polynomialPrimeFactor C) : (polynomialPrimeFactorOfDvd hM hCM P : F[X]) = P.val := rfl

/-- Local hypotheses transfer along divisor inclusion without changing their
residue polynomial or irreducibility witness. -/
theorem polynomialPrimeFactor_local_inherit {M C : F[X]} (hM : M ≠ 0) (hCM : C ∣ M)
    (H : ∀ P : F[X], Irreducible P → Prop)
    (hH : ∀ P : polynomialPrimeFactor M, H P.val (polynomialPrimeFactor_irreducible M P))
    (P : polynomialPrimeFactor C) : H P.val (polynomialPrimeFactor_irreducible C P) :=
  hH (polynomialPrimeFactorOfDvd hM hCM P)

variable [Finite F]

/-- The actual conductor and its squarefree coprime complement, with exact
primitive reciprocal descent. Degree zero and the unit modulus are included. -/
theorem exists_squarefree_reciprocal_conductor {M : F[X]}
    (hM : M.Monic) (hsM : Squarefree M) (ψ : AddChar (AdjoinRoot M) ℂ) :
    ∃ C N : F[X], C.Monic ∧ N.Monic ∧ Squarefree C ∧ Squarefree N ∧
      C * N = M ∧ IsCoprime C N ∧
      C = squarefreeAdditiveCharConductor hM hsM ψ ∧
      C.natDegree + N.natDegree = M.natDegree ∧
      ∃ η : AddChar (AdjoinRoot C) ℂ, η.IsPrimitive ∧
        (∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) ∧
        ∀ f : F[X], IsCoprime f M →
          η (Ring.inverse (AdjoinRoot.mk C f)) = ψ (Ring.inverse (AdjoinRoot.mk M f)) := by
  let C := squarefreeAdditiveCharConductor hM hsM ψ
  obtain ⟨hC, hCM, hsC⟩ := squarefreeAdditiveCharConductor_properties hM hsM ψ
  let N := M / C
  have hprod : C * N = M := EuclideanDomain.mul_div_cancel' hC.ne_zero hCM
  have hN : N.Monic := hC.of_mul_monic_left (hprod.symm ▸ hM)
  have hsN : Squarefree N := fun x hx =>
    hsM x (hx.trans (EuclideanDomain.div_dvd_of_dvd hCM))
  have hCN : IsCoprime C N := (IsRelPrime.of_squarefree_mul (hprod.symm ▸ hsM)).isCoprime
  have hdeg : C.natDegree + N.natDegree = M.natDegree := by
    rw [← Polynomial.natDegree_mul hC.ne_zero hN.ne_zero, hprod]
  obtain ⟨η, hη, heval⟩ := exists_primitive_squarefree_conductor_factor hM hsM ψ
  exact ⟨C, N, hC, hN, hsC, hsN, hprod, hCN, rfl, hdeg, η, hη, heval,
    fun f hf => addChar_divisor_factor_reciprocal hCM heval hf⟩

omit [Finite F] in
/-- Trivial additive characters retain the unit conductor. -/
@[simp] theorem reciprocal_conductor_trivial {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) : squarefreeAdditiveCharConductor hM hsM
      (0 : AddChar (AdjoinRoot M) ℂ) = 1 := squarefreeAdditiveCharConductor_zero hM hsM

/-- Every additive phase on a nonzero polynomial quotient has unit norm. -/
theorem norm_addChar_polynomial_quotient {C : F[X]} (hC : C ≠ 0)
    (η : AddChar (AdjoinRoot C) ℂ) (x : AdjoinRoot C) : ‖η x‖ = 1 := by
  let : Finite (AdjoinRoot C) := finite_quotient_span_polynomial hC
  exact η.norm_apply x

/-- Unit inverse phases supply the boundedness needed by multiplicative Fourier. -/
theorem norm_addChar_unit_inverse_le_one {C : F[X]} (hC : C ≠ 0)
    (η : AddChar (AdjoinRoot C) ℂ) (u : (AdjoinRoot C)ˣ) :
    ‖η (↑(u⁻¹) : AdjoinRoot C)‖ ≤ 1 :=
  (norm_addChar_polynomial_quotient hC η _).le

omit [Finite F] in
/-- Möbius degree sums descend on exactly the original support. -/
theorem reciprocal_mobius_degree_sum_descent {M C : F[X]} (hCM : C ∣ M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) (k : ℕ) :
    (∑' A : {A : MonicDegree F k // IsCoprime A.val M},
      (moebius A.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M A.val.val))) =
    ∑' A : {A : MonicDegree F k // IsCoprime A.val M},
      (moebius A.val.val : ℂ) * η (Ring.inverse (AdjoinRoot.mk C A.val.val)) := by
  apply tsum_congr
  intro A
  rw [addChar_divisor_factor_reciprocal hCM hη A.property]

omit [Finite F] in
/-- Writing M=C*N retains the complementary factor in the support predicate. -/
theorem reciprocal_mobius_degree_sum_descent_product {M C N : F[X]} (hprod : C * N = M)
    {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) (k : ℕ) :
    (∑' A : {A : MonicDegree F k // IsCoprime A.val M},
      (moebius A.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M A.val.val))) =
    ∑' A : {A : MonicDegree F k // IsCoprime A.val (C*N)},
      (moebius A.val.val : ℂ) * η (Ring.inverse (AdjoinRoot.mk C A.val.val)) := by
  subst M
  exact reciprocal_mobius_degree_sum_descent (dvd_mul_right C N) hη k

/-- A degree-zero original modulus has conductor and complement both equal to one. -/
theorem reciprocal_conductor_degree_zero {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) (ψ : AddChar (AdjoinRoot M) ℂ) (hd : M.natDegree = 0) :
    squarefreeAdditiveCharConductor hM hsM ψ = 1 ∧
      M / squarefreeAdditiveCharConductor hM hsM ψ = 1 := by
  obtain ⟨hC, hCM, _⟩ := squarefreeAdditiveCharConductor_properties hM hsM ψ
  have hM1 : M = 1 := hM.natDegree_eq_zero.mp hd
  have hC1 : squarefreeAdditiveCharConductor hM hsM ψ = 1 :=
    hC.isUnit_iff.mp (isUnit_of_dvd_one (hM1 ▸ hCM))
  exact ⟨hC1, by rw [hC1, hM1, EuclideanDomain.div_one]⟩

omit [Finite F] in
/-- Arbitrary weighted double sums descend with both original unit supports. -/
theorem reciprocal_weighted_double_sum_descent {A B : Type*} {M C : F[X]}
    (hCM : C ∣ M) {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    (p : A → F[X]) (q : B → F[X]) (hp : ∀ a, IsCoprime (p a) M)
    (hq : ∀ b, IsCoprime (q b) M) (w : A → B → ℂ) :
    (∑' a, ∑' b, w a b * ψ (Ring.inverse (AdjoinRoot.mk M (p a)) *
      Ring.inverse (AdjoinRoot.mk M (q b)))) =
    ∑' a, ∑' b, w a b * η (Ring.inverse (AdjoinRoot.mk C (p a)) *
      Ring.inverse (AdjoinRoot.mk C (q b))) := by
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  rw [addChar_divisor_factor_reciprocal_mul hCM hη (hp a) (hq b)]

omit [Finite F] in
/-- Product-indexed reciprocal sums also keep the original support explicitly. -/
theorem reciprocal_weighted_product_sum_descent {A B : Type*} {M C N : F[X]}
    (hprod : C * N = M) {ψ : AddChar (AdjoinRoot M) ℂ} {η : AddChar (AdjoinRoot C) ℂ}
    (hη : ∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f))
    (p : A → F[X]) (q : B → F[X]) (w : A → B → ℂ) :
    (∑' a, ∑' b, if IsCoprime (p a * q b) M then
      w a b * ψ (Ring.inverse (AdjoinRoot.mk M (p a * q b))) else 0) =
    ∑' a, ∑' b, if IsCoprime (p a * q b) (C*N) then
      w a b * η (Ring.inverse (AdjoinRoot.mk C (p a * q b))) else 0 := by
  have hCM : C ∣ M := hprod ▸ dvd_mul_right C N
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  rw [hprod]
  split_ifs with h
  · rw [addChar_divisor_factor_reciprocal hCM hη h]
  · rfl

end
end ChowlaAndTwinPrimeOverFqT
