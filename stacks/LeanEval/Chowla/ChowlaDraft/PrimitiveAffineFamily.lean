module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NoncoprimeMobiusReduction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Primitive affine families

Normalizes tuples of affine polynomials `a + M·f` into primitive form, with gcd, degree-gap and cross-difference properties, and rewrites the Möbius product in the primitive form.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- Canonical gcd reduction preserves monicity and records the exact degree loss. -/
theorem monic_primitive_affine_gcd_properties {a M : F[X]} (ha : a.Monic) (hM : M.Monic) :
    (gcd a M).Monic ∧ (a / gcd a M).Monic ∧ (M / gcd a M).Monic ∧
      IsCoprime (M / gcd a M) (a / gcd a M) ∧
      a = gcd a M * (a / gcd a M) ∧ M = gcd a M * (M / gcd a M) ∧
      a.natDegree = (gcd a M).natDegree + (a / gcd a M).natDegree ∧
      M.natDegree = (gcd a M).natDegree + (M / gcd a M).natDegree := by
  have hD : (gcd a M).Monic := monic_gcd_of_left_ne_zero ha.ne_zero
  have hDa : gcd a M * (a / gcd a M) = a :=
    EuclideanDomain.mul_div_cancel' hD.ne_zero (gcd_dvd_left a M)
  have hDM : gcd a M * (M / gcd a M) = M :=
    EuclideanDomain.mul_div_cancel' hD.ne_zero (gcd_dvd_right a M)
  have ha₀ : (a / gcd a M).Monic := hD.of_mul_monic_left (hDa.symm ▸ ha)
  have hM₀ : (M / gcd a M).Monic := hD.of_mul_monic_left (hDM.symm ▸ hM)
  refine ⟨hD, ha₀, hM₀, (isCoprime_div_gcd_div_gcd hM.ne_zero).symm,
    hDa.symm, hDM.symm, ?_, ?_⟩
  · calc
      a.natDegree = (gcd a M * (a / gcd a M)).natDegree := congrArg natDegree hDa.symm
      _ = _ := natDegree_mul hD.ne_zero ha₀.ne_zero
  · calc
      M.natDegree = (gcd a M * (M / gcd a M)).natDegree := congrArg natDegree hDM.symm
      _ = _ := natDegree_mul hD.ne_zero hM₀.ne_zero

variable {ι : Type*}

/-- Every family of monic affine pairs has canonical common factors and monic
primitive pairs, with common-factor degrees subtracted from both entries. -/
theorem exists_monic_primitive_affine_family (a M : ι → F[X])
    (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic) :
    ∃ D a₀ M₀ : ι → F[X], ∀ i,
      D i = gcd (a i) (M i) ∧ (D i).Monic ∧ (a₀ i).Monic ∧ (M₀ i).Monic ∧
      IsCoprime (M₀ i) (a₀ i) ∧ a i = D i*a₀ i ∧ M i = D i*M₀ i ∧
      (a i).natDegree = (D i).natDegree+(a₀ i).natDegree ∧
      (M i).natDegree = (D i).natDegree+(M₀ i).natDegree := by
  refine ⟨fun i => gcd (a i) (M i), fun i => a i / gcd (a i) (M i),
    fun i => M i / gcd (a i) (M i), fun i => ?_⟩
  exact ⟨rfl, monic_primitive_affine_gcd_properties (ha i) (hM i)⟩

/-- Both primitive degrees are no larger than the corresponding original degrees. -/
theorem primitive_affine_natDegree_le {D a M a₀ M₀ : F[X]}
    (ha : a.natDegree = D.natDegree+a₀.natDegree)
    (hM : M.natDegree = D.natDegree+M₀.natDegree) :
    a₀.natDegree ≤ a.natDegree ∧ M₀.natDegree ≤ M.natDegree := by omega

/-- The excluded affine degree coincidence is invariant under common-factor reduction. -/
theorem primitive_affine_degree_gap_iff {D a M a₀ M₀ : F[X]}
    (ha : a.natDegree = D.natDegree+a₀.natDegree)
    (hM : M.natDegree = D.natDegree+M₀.natDegree) (d : ℕ) :
    a₀.natDegree ≠ d+M₀.natDegree ↔ a.natDegree ≠ d+M.natDegree := by omega

/-- Every nonnegative real degree bound descends to the primitive pair. -/
theorem primitive_affine_real_degree_bounds {D a M a₀ M₀ : F[X]}
    (ha : a.natDegree = D.natDegree+a₀.natDegree)
    (hM : M.natDegree = D.natDegree+M₀.natDegree) {A H : ℝ} {d : ℕ}
    (ha_bound : (a.natDegree : ℝ) ≤ A*d) (hM_bound : (M.natDegree : ℝ) ≤ H*d) :
    (a₀.natDegree : ℝ) ≤ A*d ∧ (M₀.natDegree : ℝ) ≤ H*d := by
  obtain ⟨ha₀, hM₀⟩ := primitive_affine_natDegree_le ha hM
  exact ⟨(Nat.cast_le.mpr ha₀).trans ha_bound, (Nat.cast_le.mpr hM₀).trans hM_bound⟩

/-- The rational cross-difference factors by the two common factors. -/
theorem primitive_affine_cross_difference (D a₀ M₀ : ι → F[X]) (i j : ι) :
    (D i*a₀ i)*(D j*M₀ j) - (D j*a₀ j)*(D i*M₀ i) =
      D i*D j*(a₀ i*M₀ j-a₀ j*M₀ i) := by ring

/-- Distinct original rational forms remain distinct after removing their common factors. -/
theorem primitive_affine_rational_distinct (D a M a₀ M₀ : ι → F[X])
    (ha : ∀ i, a i=D i*a₀ i) (hM : ∀ i, M i=D i*M₀ i)
    (hne : ∀ i j, i ≠ j → a i*M j-a j*M i ≠ 0) :
    ∀ i j, i ≠ j → a₀ i*M₀ j-a₀ j*M₀ i ≠ 0 := by
  intro i j hij heq
  apply hne i j hij
  rw [ha i, ha j, hM i, hM j, primitive_affine_cross_difference, heq, mul_zero]

variable [Fintype ι]

/-- Exact common-factor reduction of the Möbius product. Each factor remains
inside Möbius, preserving its principal-character coprimality restriction. -/
theorem prod_moebius_eq_primitive_affine (D a M a₀ M₀ : ι → F[X])
    (ha : ∀ i, a i=D i*a₀ i) (hM : ∀ i, M i=D i*M₀ i) (g : F[X]) :
    (∏ i, moebius (a i+g*M i)) = ∏ i, moebius (D i*(a₀ i+g*M₀ i)) := by
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  rw [ha i, hM i]
  ring

/-- A nonsquarefree common factor forces every Möbius product to vanish. -/
theorem prod_moebius_primitive_affine_eq_zero (D a₀ M₀ : ι → F[X])
    (hD : ∃ i, ¬Squarefree (D i)) (g : F[X]) :
    (∏ i, moebius (D i*(a₀ i+g*M₀ i))) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hD
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply moebius_of_not_squarefree
  intro hs
  exact hi (hs.squarefree_of_dvd (dvd_mul_right (D i) (a₀ i+g*M₀ i)))

/-- The exact product reduction commutes with summing over a monic stratum. -/
theorem tsum_moebius_eq_primitive_affine (D a M a₀ M₀ : ι → F[X])
    (ha : ∀ i, a i=D i*a₀ i) (hM : ∀ i, M i=D i*M₀ i) (d : ℕ) :
    (∑' g : {g : F[X] // g.Monic ∧ g.natDegree=d}, ∏ i, moebius (a i+g.val*M i)) =
    ∑' g : {g : F[X] // g.Monic ∧ g.natDegree=d},
      ∏ i, moebius (D i*(a₀ i+g.val*M₀ i)) := by
  apply tsum_congr
  intro g
  exact prod_moebius_eq_primitive_affine D a M a₀ M₀ ha hM g.val

/-- A nonsquarefree common factor annihilates the full monic-stratum correlation. -/
theorem tsum_moebius_primitive_affine_eq_zero (D a₀ M₀ : ι → F[X])
    (hD : ∃ i, ¬Squarefree (D i)) (d : ℕ) :
    (∑' g : {g : F[X] // g.Monic ∧ g.natDegree=d},
      ∏ i, moebius (D i*(a₀ i+g.val*M₀ i))) = 0 := by
  simp only [prod_moebius_primitive_affine_eq_zero D a₀ M₀ hD, tsum_zero]

/-- Divisibility by a fixed nonzero polynomial gives a fixed total degree cost. -/
theorem sum_natDegree_le_card_mul_of_dvd {h : F[X]} (hh : h ≠ 0)
    (D : ι → F[X]) (hD : ∀ i, D i ∣ h) :
    (∑ i, (D i).natDegree) ≤ Fintype.card ι*h.natDegree := by
  calc
    _ ≤ ∑ _i : ι, h.natDegree :=
      Finset.sum_le_sum (fun i _ => natDegree_le_of_dvd (hD i) hh)
    _ = _ := by simp

omit [Fintype ι] in
/-- Any linear combination of an affine pair is divisible by its common factor. -/
theorem affine_gcd_dvd_linear_combination (a M u v : F[X]) :
    gcd a M ∣ u*a+v*M :=
  dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left a M) u)
    (dvd_mul_of_dvd_right (gcd_dvd_right a M) v)

omit [Fintype ι] in
/-- An affine relation forces common-factor support on the fixed shift when its
coefficient is coprime to the common factor. That hypothesis cannot be omitted. -/
theorem affine_gcd_dvd_of_shift_relation {a M h u v : F[X]}
    (hcop : IsCoprime (gcd a M) u) (he : a=u*h+v*M) : gcd a M ∣ h := by
  apply hcop.dvd_of_dvd_mul_left
  have hd := dvd_sub (gcd_dvd_left a M)
    (dvd_mul_of_dvd_right (gcd_dvd_right a M) v)
  convert hd using 1
  rw [he]
  ring

/-- A fixed shift expressed as a linear combination of each pair bounds the
sum of all common-factor degrees uniformly in the family. -/
theorem sum_natDegree_affine_gcd_le_of_fixed_shift (a M u v : ι → F[X])
    {h : F[X]} (hh : h ≠ 0) (he : ∀ i, h=u i*a i+v i*M i) :
    (∑ i, (gcd (a i) (M i)).natDegree) ≤ Fintype.card ι*h.natDegree := by
  apply sum_natDegree_le_card_mul_of_dvd hh
  intro i
  rw [he i]
  exact affine_gcd_dvd_linear_combination _ _ _ _

end ChowlaAndTwinPrimeOverFqT
