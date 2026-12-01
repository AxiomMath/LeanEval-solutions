module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Order of an element of a number field at a prime, via fractional ideals

`ord v x = count (x)` and its relation with the `v`-adic valuation.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Cl2

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors

variable {O : Type*} [CommRing O] [IsDedekindDomain O] {K : Type*} [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The order of `x ∈ K` at the prime `v`: the multiplicity of `v` in the principal fractional
ideal `(x)`. -/
def ord (v : HeightOneSpectrum O) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton O⁰ x)

theorem ord_mul (v : HeightOneSpectrum O) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x * y) = ord v x + ord v y := by
  unfold ord
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul]
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.2 hx
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.2 hy

theorem ord_inv (v : HeightOneSpectrum O) (x : K) : ord v x⁻¹ = - ord v x := by
  unfold ord
  rw [← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv]

theorem ord_pow (v : HeightOneSpectrum O) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ord v (x ^ n) = n * ord v x := by
  induction n with
  | zero => simp [ord, FractionalIdeal.count_one]
  | succ n ih => rw [pow_succ, ord_mul v (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem ord_algebraMap (v : HeightOneSpectrum O) {r : O} (hr : r ≠ 0) :
    ord v (algebraMap O K r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal O)).factors := by
  unfold ord
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe]
  simpa using hr

theorem valuation_eq_exp_neg_ord (v : HeightOneSpectrum O) {x : K} (hx : x ≠ 0) :
    v.valuation K x = exp (-ord v x) := by
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective O⁰ x
  have hnd' : IsLocalization.mk' K n d = x := hnd
  subst hnd'
  have hd0 : (d : O) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hdK : algebraMap O K d ≠ 0 := by
    simpa using hd0
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hx
  have hnK : algebraMap O K n ≠ 0 := by simpa using hn0
  have e : (IsLocalization.mk' K n d : K) = algebraMap O K n * (algebraMap O K d)⁻¹ := by
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv]
  rw [e, ord_mul v hnK (inv_ne_zero hdK), ord_inv, ord_algebraMap v hn0, ord_algebraMap v hd0,
    ← e, valuation_of_mk', v.intValuation_if_neg hn0, v.intValuation_if_neg hd0, ← exp_sub]
  congr 1
  ring

end KLOS.MordellWeil.Weak.Cl2

end
