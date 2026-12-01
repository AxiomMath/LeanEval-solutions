module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BasisPoleGenusBound
public import LeanEval.Chowla.ChowlaDraft.KummerCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pole divisor and genus of the Kummer cover

Bounds the pole divisor of the Kummer root in terms of the total exponent, giving a Riemann–Roch estimate and a genus bound independent of the scalar twist.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero Classical
open WithZero
noncomputable section

section General
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- An effective bound for a power bounds the corresponding multiple of the root's pole divisor. -/
theorem nsmul_polarDivisor_le_of_pow_memRRspace
    (m : ℕ) {y : K} {D : DivisorA k K} (hD : 0 ≤ D)
    (hmem : memRRspace k K D (y^m)) : m • polarDivisor k K y ≤ D := by
  by_cases hy : y=0
  · subst y
    simpa only [polarDivisor_zero, nsmul_zero] using hD
  intro P
  let d : ℤ := -(principalDivisorA k K (Additive.ofMul (Units.mk0 y hy)) P)
  have hval : placeValuation k K P y=exp d :=
    placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul (Units.mk0 y hy)) P
  have hpol : polarDivisor k K y P=max d 0 := by
    simp only [polarDivisor, dite_eq_right hy, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, d]
  change (m : ℤ)*(polarDivisor k K y P) ≤ D P
  rw [hpol]
  by_cases hd : d≤0
  · simpa only [max_eq_right hd, mul_zero, Finsupp.zero_apply] using hD P
  have hm := hmem P
  rw [map_pow, hval, ←exp_nsmul] at hm
  rw [max_eq_left (le_of_lt (lt_of_not_ge hd))]
  exact exp_le_exp.mp hm

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- Products of functions add their effective divisor allowances. -/
theorem memRRspace_finset_prod {ι : Type*} (s : Finset ι)
    (D : ι → DivisorA k K) (f : ι → K) (hf : ∀ i∈s, memRRspace k K (D i) (f i)) :
    memRRspace k K (∑ i∈s, D i) (∏ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memRRspace.one_mem (k := k) (K := K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact memRRspace.mul_mem (k := k) (K := K) (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Subtracting a scalar from the coordinate introduces no additional pole. -/
theorem memRRspace_coordinate_sub_scalar (a : k) :
    memRRspace k K (polarDivisor k K (XK k K)) (XK k K-algebraMap k K a) := by
  have hx := memRRspace_polarDivisor_of_ne_zero k K (XK_ne_zero k K)
  have hc : memRRspace k K 0 (algebraMap k K a) := by
    simpa only [Algebra.smul_def, mul_one] using
      memRRspace.smul_mem (k := k) (K := K) a (memRRspace.one_mem (k := k) (K := K))
  exact (RRspace k K (polarDivisor k K (XK k K))).sub_mem hx
    (memRRspace.memRRspace_mono (k := k) (K := K) (polarDivisor_nonneg k K _) hc)
end General

namespace KummerCoverData
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- The total exponent controls the poles independently of the scalar twist. -/
theorem root_pow_mem :
    memRRspace k (KummerCover D)
      ((∑ i, D.exponent i) • polarDivisor k (KummerCover D) (XK k (KummerCover D)))
      (D.root^D.m) := by
  let L := KummerCover D
  let B := polarDivisor k L (XK k L)
  have hf (i : ι) := memRRspace.pow_mem (k := k) (K := L)
    (memRRspace_coordinate_sub_scalar k L (D.point i)) (D.exponent i)
  have hprod := memRRspace_finset_prod k L Finset.univ (fun i => D.exponent i • B)
    (fun i => (XK k L-algebraMap k L (D.point i))^(D.exponent i)) (fun i _ => hf i)
  rw [←Finset.sum_smul] at hprod
  have htw := memRRspace.smul_mem (k := k) (K := L) D.twist hprod
  rw [D.root_equation]
  change memRRspace k L ((∑ i, D.exponent i) • B) (algebraMap k⟮X⟯ L D.rhs)
  have hmap (f : k[X]) : algebraMap k⟮X⟯ L (algebraMap k[X] k⟮X⟯ f) =
      algebraMap k[X] L f := (IsScalarTower.algebraMap_apply k[X] k⟮X⟯ L f).symm
  have hC (c : k) : algebraMap k[X] L (Polynomial.C c)=algebraMap k L c :=
    (IsScalarTower.algebraMap_apply k k[X] L c).symm
  simpa only [rhs, rhsPolynomial, hmap, map_mul, map_prod, map_pow, map_sub,
    hC, ←RatFunc.algebraMap_X, Algebra.smul_def, XK, B] using htw

/-- The actual pole divisor of the root obeys the power equation's divisor bound. -/
theorem root_polar_nsmul_le :
    D.m • polarDivisor k (KummerCover D) D.root ≤
      (∑ i, D.exponent i) • polarDivisor k (KummerCover D) (XK k (KummerCover D)) :=
  nsmul_polarDivisor_le_of_pow_memRRspace k (KummerCover D) D.m
    (nsmul_nonneg (polarDivisor_nonneg k (KummerCover D) _) _) D.root_pow_mem

/-- The root's pole degree is at most the total exponent, uniformly in all scalar twists. -/
theorem root_polar_degree_le [IsFullConstantField k (KummerCover D)] :
    deg k (KummerCover D) (polarDivisor k (KummerCover D) D.root) ≤ (∑ i, D.exponent i : ℕ) := by
  have h := deg_mono k (KummerCover D) D.root_polar_nsmul_le
  rw [deg_nsmul, deg_nsmul, deg_polarX_eq_finrank, D.finrank] at h
  have hm : (0 : ℤ)< D.m := by exact_mod_cast D.m_pos
  nlinarith

/-- A uniform coarse genus bound follows from the actual Kummer power basis. -/
theorem genus_le [IsFullConstantField k (KummerCover D)] :
    (genus k (KummerCover D) : ℤ) ≤ (D.m : ℤ)^2*(∑ i, D.exponent i : ℕ)+1-D.m := by
  have h := genus_le_power_basis_pole_bound k (KummerCover D) D.powerBasis
    (polarDivisor k (KummerCover D) D.root) (polarDivisor_nonneg k (KummerCover D) _)
    (by simpa only [D.powerBasis_gen] using
      memRRspace_polarDivisor_of_ne_zero k (KummerCover D) D.root_ne_zero)
  rw [D.powerBasis_dim] at h
  have hd := D.root_polar_degree_le
  nlinarith [sq_nonneg (D.m : ℤ)]

end KummerCoverData
end
end ChowlaAndTwinPrimeOverFqT
