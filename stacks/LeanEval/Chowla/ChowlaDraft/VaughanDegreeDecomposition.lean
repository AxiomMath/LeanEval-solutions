import Mathlib
import LeanEval.Chowla.ChowlaDraft.VaughanDivisorReindex

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Degree decomposition of the Vaughan identity

Reindexing complex divisor weights by the two monic factor degrees and the exact degree-summed Vaughan identity with an arbitrary phase.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- Reindex an arbitrary complex divisor weight into its two monic factor degrees. -/
theorem tsum_monicDegree_divisors_phase (d : ℕ) (W : F[X] → F[X] → ℂ) :
    (∑' f : MonicDegree F d, ∑' x : monicDivisors f.val, W f.val x.val) =
      ∑ k ∈ Finset.range (d+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
        W (x.val*y.val) x.val := by
  let : ∀ k : ℕ, Fintype (MonicDegree F k) := fun _ => Fintype.ofFinite _
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors f.val) :=
    fun f => @Fintype.ofFinite _ (finite_monicDivisors_of_ne_zero f.prop.1.ne_zero)
  simp only [tsum_fintype]
  calc
    _ = ∑ z : (f : MonicDegree F d) × monicDivisors f.val, W z.1.val z.2.val :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z : (k : Fin (d+1)) × (MonicDegree F k × MonicDegree F (d-k)),
        W (z.2.1.val*z.2.2.val) z.2.1.val :=
      ((monicFactorPairsEquiv (F := F) d).sum_comp (fun z => W z.1.val z.2.val)).symm
    _ = ∑ k : Fin (d+1), ∑ x : MonicDegree F k, ∑ y : MonicDegree F (d-k),
        W (x.val*y.val) x.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ∑ x : MonicDegree F k, ∑ y : MonicDegree F (d-k), W (x.val*y.val) x.val) (d+1)

omit [Finite F] in
/-- The short coefficient removes every degree beyond twice the cutoff. -/
theorem vaughan_short_degree_truncation (U d : ℕ) (w : F[X] → ℂ) :
    (∑ k ∈ Finset.range (d+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
      vaughanShortCoefficient U x.val*w (x.val*y.val)) =
      ∑ k ∈ Finset.range (min (2*U) d+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
        vaughanShortCoefficient U x.val*w (x.val*y.val) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hkd hkcut
  have hk : 2*U< k := by simp only [Finset.mem_range] at hkd hkcut; omega
  have hz (x : MonicDegree F k) : vaughanShortCoefficient U x.val=0 :=
    vaughanShortCoefficient_eq_zero x.prop.1 (by rwa [x.prop.2])
  simp only [hz,zero_mul,tsum_zero]

omit [Finite F] in
/-- The long convolution leaves exactly the two long degree ranges. -/
theorem vaughan_long_degree_truncation (U d : ℕ) (w : F[X] → ℂ) :
    (∑ k ∈ Finset.range (d+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
      if U< x.val.natDegree then
        (moebius x.val : ℂ)*vaughanLongCoefficient U ((x.val*y.val)/x.val)*w (x.val*y.val) else 0) =
      ∑ k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k),
        ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
          (moebius x.val : ℂ)*vaughanLongCoefficient U y.val*w (x.val*y.val) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have hdiv (x : MonicDegree F k) (y : MonicDegree F (d-k)) : (x.val*y.val)/x.val=y.val :=
    (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ x.prop.1.ne_zero (dvd_mul_right x.val y.val)).mpr rfl
  have hx (x : MonicDegree F k) : x.val.natDegree=k := x.prop.2
  simp only [hdiv,hx]
  by_cases hk : U< k
  · by_cases hy : U< d-k
    · simp only [hk,hy,and_self,ite_true]
    · have hz (y : MonicDegree F (d-k)) : vaughanLongCoefficient U y.val=0 :=
        vaughanLongCoefficient_eq_zero y.prop.1 (by rw [y.prop.2]; omega)
      simp only [hk,hy,true_and,ite_false,ite_true,hz,mul_zero,zero_mul,tsum_zero]
  · simp only [hk,false_and,ite_false,tsum_zero]

/-- Exact degree-summed complex Vaughan identity with an arbitrary phase.
All original-modulus indicators can be retained inside w. -/
theorem vaughan_degree_decomposition (U d : ℕ) (hUd : U< d) (w : F[X] → ℂ) :
    (∑' f : MonicDegree F d, (moebius f.val : ℂ)*w f.val) =
      -(∑ k ∈ Finset.range (min (2*U) d+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
        vaughanShortCoefficient U x.val*w (x.val*y.val)) +
      ∑ k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k),
        ∑' x : MonicDegree F k, ∑' y : MonicDegree F (d-k),
          (moebius x.val : ℂ)*vaughanLongCoefficient U y.val*w (x.val*y.val) := by
  have he : (∑' f : MonicDegree F d, (moebius f.val : ℂ)*w f.val) =
      -(∑' f : MonicDegree F d, ∑' x : monicDivisors f.val,
        vaughanShortCoefficient U x.val*w f.val) +
      ∑' f : MonicDegree F d, ∑' x : monicDivisors f.val,
        if U< x.val.natDegree then
          (moebius x.val : ℂ)*vaughanLongCoefficient U (f.val/x.val)*w f.val else 0 := by
    let := Fintype.ofFinite (MonicDegree F d)
    let : ∀ f : MonicDegree F d, Fintype (monicDivisors f.val) :=
      fun f => @Fintype.ofFinite _ (finite_monicDivisors_of_ne_zero f.prop.1.ne_zero)
    simp only [tsum_fintype]
    rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    rw [moebius_vaughan_coefficients f.prop.1 (by rwa [f.prop.2])]
    simp only [tsum_fintype,add_mul,neg_mul,Finset.sum_mul,ite_mul,zero_mul]
  rw [tsum_monicDegree_divisors_phase d (fun f x => vaughanShortCoefficient U x*w f),
    tsum_monicDegree_divisors_phase d (fun f x => if U< x.natDegree then
      (moebius x : ℂ)*vaughanLongCoefficient U (f/x)*w f else 0)] at he
  rw [vaughan_short_degree_truncation,vaughan_long_degree_truncation] at he
  exact he

end
end ChowlaAndTwinPrimeOverFqT
