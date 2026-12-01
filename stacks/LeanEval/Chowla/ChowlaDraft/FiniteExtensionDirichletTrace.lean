import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteExtensionMinpolyFibers
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.VonMangoldt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Exact finite-extension traces grouped by minimal polynomial and prime powers. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The degree-[K:F] prime power attached to an element of a finite extension. -/
def finiteExtensionMinpolyPower (F K : Type*) [Field F] [Field K] [Algebra F K] (x : K) : F[X] :=
  minpoly F x ^ (Module.finrank F K / (minpoly F x).natDegree)

variable [Finite K]

/-- The complementary degree in the minimal-polynomial power is positive. -/
theorem finiteExtensionMinpolyPower_exponent_pos (x : K) :
    0 < Module.finrank F K / (minpoly F x).natDegree := by
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  exact Nat.div_pos (Nat.le_of_dvd Module.finrank_pos (minpoly.degree_dvd hi))
    (minpoly.natDegree_pos hi)

/-- Minimal-polynomial powers are monic. -/
theorem finiteExtensionMinpolyPower_monic (x : K) : (finiteExtensionMinpolyPower F K x).Monic :=
  (minpoly.monic (Algebra.IsIntegral.isIntegral x)).pow _

/-- Minimal-polynomial powers all have the full extension degree. -/
theorem finiteExtensionMinpolyPower_natDegree (x : K) :
    (finiteExtensionMinpolyPower F K x).natDegree = Module.finrank F K := by
  rw [finiteExtensionMinpolyPower,natDegree_pow,
    Nat.div_mul_cancel (minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x))]

/-- The extension power viewed in the exact monic degree shell. -/
def finiteExtensionMinpolyPowerDegree (x : K) : MonicDegree F (Module.finrank F K) :=
  ⟨finiteExtensionMinpolyPower F K x,finiteExtensionMinpolyPower_monic x,
    finiteExtensionMinpolyPower_natDegree x⟩

/-- Its von Mangoldt value is the degree of the element's minimal polynomial. -/
theorem vonMangoldt_finiteExtensionMinpolyPower (x : K) :
    vonMangoldt (finiteExtensionMinpolyPower F K x) = (minpoly F x).natDegree := by
  exact vonMangoldt_prime_pow (minpoly.monic (Algebra.IsIntegral.isIntegral x))
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
    (finiteExtensionMinpolyPower_exponent_pos x)

omit [Finite K] in
/-- Equal positive powers of monic irreducibles have the same prime base. -/
theorem monic_irreducible_eq_of_pow_eq {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPi : Irreducible P) (hQi : Irreducible Q) {a b : ℕ} (ha : 0< a)
    (hpow : P^a=Q^b) : P=Q := by
  apply eq_of_monic_of_associated hP hQ
  apply hPi.associated_of_dvd hQi
  apply hPi.prime.dvd_of_dvd_pow
  rw [←hpow]
  exact dvd_pow_self P (Nat.ne_of_gt ha)

/-- Fibers over a monic irreducible power are exactly minimal-polynomial fibers. -/
theorem finiteExtensionMinpolyPower_eq_prime_pow_iff {P : F[X]} (hP : P.Monic)
    (hPi : Irreducible P) {m : ℕ} (hdeg : (P^m).natDegree = Module.finrank F K) (x : K) :
    finiteExtensionMinpolyPower F K x = P^m ↔ minpoly F x = P := by
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  constructor
  · intro h
    exact monic_irreducible_eq_of_pow_eq (minpoly.monic hi) hP (minpoly.irreducible hi) hPi
      (finiteExtensionMinpolyPower_exponent_pos x) h
  · intro h
    have hPd : 0< P.natDegree := by
      have hp0 : P.natDegree ≠ 0 := (not_congr hP.natDegree_eq_zero).mpr hPi.ne_one
      exact Nat.pos_of_ne_zero hp0
    rw [finiteExtensionMinpolyPower,h,←hdeg,natDegree_pow,Nat.mul_div_cancel _ hPd]

variable [Finite F]

/-- Each extension-power fiber has exactly the polynomial von Mangoldt weight. -/
theorem card_finiteExtensionMinpolyPower_fiber (f : MonicDegree F (Module.finrank F K)) :
    Nat.card {x : K // finiteExtensionMinpolyPower F K x = f.val} = vonMangoldt f.val := by
  by_cases hΛ : vonMangoldt f.val = 0
  · have he : IsEmpty {x : K // finiteExtensionMinpolyPower F K x = f.val} := by
      constructor
      intro x
      have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x.val : IsIntegral F x.val)
      have hz := vonMangoldt_finiteExtensionMinpolyPower (F := F) x.val
      rw [x.property,hΛ] at hz
      omega
    rw [hΛ]
    exact Nat.card_eq_zero.mpr (Or.inl he)
  · obtain ⟨P,m,hP,hPi,hm,hpow⟩ := exists_prime_pow_of_vonMangoldt_ne_zero f.property.1 hΛ
    have hdeg : (P^m).natDegree = Module.finrank F K := hpow ▸ f.property.2
    have he : {x : K // finiteExtensionMinpolyPower F K x = f.val} ≃
        {x : K // minpoly F x = P} := Equiv.subtypeEquivRight (fun x => by
      rw [hpow]
      exact finiteExtensionMinpolyPower_eq_prime_pow_iff hP hPi hdeg x)
    rw [Nat.card_congr he,card_minpoly_fiber hP hPi,hpow,vonMangoldt_prime_pow hP hPi hm]
    apply ite_eq_left
    rw [←hdeg,natDegree_pow]
    exact dvd_mul_left _ _

/-- Grouping extension elements by their degree-n prime power gives the exact von Mangoldt sum. -/
theorem tsum_finiteExtensionMinpolyPower (w : F[X] → ℂ) :
    (∑' x : K, w (finiteExtensionMinpolyPower F K x)) =
      ∑' f : MonicDegree F (Module.finrank F K), (vonMangoldt f.val : ℂ)*w f.val := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (MonicDegree F (Module.finrank F K))
  symm
  simp only [tsum_fintype]
  calc
    _ = ∑ f : MonicDegree F (Module.finrank F K),
        ∑ _x : {x : K // finiteExtensionMinpolyPowerDegree (F := F) x = f}, w f.val := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←Nat.card_eq_fintype_card]
      have he : {x : K // finiteExtensionMinpolyPowerDegree (F := F) x = f} ≃
          {x : K // finiteExtensionMinpolyPower F K x = f.val} :=
        Equiv.subtypeEquivRight (fun x => Subtype.ext_iff)
      rw [Nat.card_congr he,card_finiteExtensionMinpolyPower_fiber]
    _ = _ := Fintype.sum_fiberwise' (finiteExtensionMinpolyPowerDegree (F := F)) (fun f => w f.val)

/-- The finite-extension character trace is the actual degree-n von Mangoldt character sum. -/
theorem finiteExtension_dirichlet_trace (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    (∑' x : K, χ (AdjoinRoot.mk C
      (minpoly F x ^ (Module.finrank F K / (minpoly F x).natDegree)))) =
      ∑' f : MonicDegree F (Module.finrank F K),
        (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) :=
  tsum_finiteExtensionMinpolyPower (fun f => χ (AdjoinRoot.mk C f))

end
end ChowlaAndTwinPrimeOverFqT
