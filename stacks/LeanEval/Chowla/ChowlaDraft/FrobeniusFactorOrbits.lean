module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The minimal-polynomial root-realization and quotient construction below are adapted from
TauCeti/FieldTheory/GaloisGroups/Orbits.lean at commit
249571eb177ba5bb5e92afa37fdc881190bee194. The Frobenius-cycle bridge is new here.
-/

/-! Frobenius cycles of roots correspond to normalized irreducible factors. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]
variable (f : F[X]) (L : Type*) [Field L] [Algebra F L] [Finite L]
variable [Fact ((f.map (algebraMap F L)).Splits)]

/-- The action of an extension automorphism on the roots of the polynomial. -/
noncomputable def polynomialRootActionHom : Gal(L/F) →* Equiv.Perm (f.rootSet L) :=
  (Gal.galActionHom f L).comp (Gal.restrict f L)

omit [Fintype F] [Finite L] in
/-- Evaluation formula for the root-action homomorphism. -/
@[simp]
theorem polynomialRootActionHom_apply (g : Gal(L/F)) (x : f.rootSet L) :
    (polynomialRootActionHom f L g x : L) = g (x : L) :=
  Gal.galActionHom_restrict f L g x

/-- The root permutation induced by the cardinality-`F` Frobenius. -/
noncomputable def frobeniusRootPerm : Equiv.Perm (f.rootSet L) :=
  polynomialRootActionHom f L (FiniteField.frobeniusAlgEquivOfAlgebraic F L)

/-- Evaluation formula for the Frobenius root permutation. -/
@[simp]
theorem frobeniusRootPerm_apply (x : f.rootSet L) :
    (frobeniusRootPerm f L x : L) = (x : L) ^ Fintype.card F := by
  rw [frobeniusRootPerm, polynomialRootActionHom_apply,
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply]

/-- Powers of the root permutation agree with powers of the field automorphism. -/
theorem frobeniusRootPerm_pow_apply (n : ℕ) (x : f.rootSet L) :
    ((frobeniusRootPerm f L ^ n) x : L) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L) := by
  change (((polynomialRootActionHom f L) (FiniteField.frobeniusAlgEquivOfAlgebraic F L) ^ n) x : L) = _
  rw [← map_pow, polynomialRootActionHom_apply]

/-- Two roots are in the same Frobenius cycle exactly when their minimal polynomials agree. -/
theorem frobeniusRootPerm_sameCycle_iff {x y : f.rootSet L} :
    (frobeniusRootPerm f L).SameCycle x y ↔ minpoly F (x : L) = minpoly F (y : L) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have he : (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L) = (y : L) := by
      simpa only [frobeniusRootPerm_pow_apply] using congrArg Subtype.val hn
    have hm := minpoly.algEquiv_eq (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L)
    rw [he] at hm
    exact hm.symm
  · intro h
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp h.symm
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 g
    have he : (frobeniusRootPerm f L ^ n.val) x = y := by
      apply Subtype.ext
      rw [frobeniusRootPerm_pow_apply]
      exact (congrArg (fun σ : Gal(L/F) ↦ σ (x : L)) hn).trans hg
    exact ⟨(n.val : ℤ), by simpa only [zpow_natCast] using he⟩

omit [Fintype F] [Finite L] in
/-- Every normalized irreducible factor is the minimal polynomial of a root. -/
theorem exists_root_minpoly_eq_normalizedFactor (hf : f ≠ 0)
    (P : ↥((normalizedFactors f).toFinset)) :
    ∃ x : f.rootSet L, minpoly F (x : L) = (P : F[X]) := by
  classical
  have hp := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp P.prop)
  have hsplits : ((P : F[X]).map (algebraMap F L)).Splits :=
    (Fact.out (p := ((f.map (algebraMap F L)).Splits))).of_dvd
      (by simpa using hf) (Polynomial.map_dvd _ hp.2.2)
  have hdeg : ((P : F[X]).map (algebraMap F L)).natDegree ≠ 0 := by
    rw [natDegree_map]
    exact hp.1.natDegree_pos.ne'
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hsplits.roots_ne_zero hdeg)
  have hzP : aeval z (P : F[X]) = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots (hp.2.1.map (algebraMap F L)).ne_zero).mp hz
  refine ⟨⟨z, mem_rootSet.mpr ⟨hf, aeval_eq_zero_of_dvd_aeval_eq_zero hp.2.2 hzP⟩⟩, ?_⟩
  exact (minpoly.eq_of_irreducible_of_monic hp.1 hzP hp.2.1).symm

/-- Frobenius orbit classes, including fixed points, are the distinct normalized factors. -/
noncomputable def frobeniusCyclesEquivFactors (hf : f ≠ 0) :
    Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L)) ≃
      ↥((normalizedFactors f).toFinset) := by
  classical
  refine Equiv.ofBijective (Quotient.lift
    (fun x : f.rootSet L ↦ (⟨minpoly F (x : L), ?_⟩ : ↥((normalizedFactors f).toFinset)))
    (fun x y hxy ↦ Subtype.ext ((frobeniusRootPerm_sameCycle_iff f L).mp hxy))) ?_
  · apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_normalizedFactors_iff hf).mpr
    have hint : IsIntegral F (x : L) := (isAlgebraic_of_mem_rootSet x.prop).isIntegral
    exact ⟨minpoly.irreducible hint, minpoly.monic hint,
      minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.prop)⟩
  · constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_)
      exact Quotient.sound ((frobeniusRootPerm_sameCycle_iff f L).mpr (Subtype.ext_iff.mp hxy))
    · intro P
      obtain ⟨x, hx⟩ := exists_root_minpoly_eq_normalizedFactor f L hf P
      exact ⟨Quotient.mk _ x, Subtype.ext hx⟩

/-- Exact count of all Frobenius cycles, with one cycle for each fixed root. -/
theorem card_frobeniusCycles (hf : f ≠ 0) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L))) =
      (normalizedFactors f).toFinset.card := by
  rw [Nat.card_congr (frobeniusCyclesEquivFactors f L hf), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- For a separable polynomial the cycle count equals the number of factors with multiplicity. -/
theorem card_frobeniusCycles_of_separable (hf : f ≠ 0) (hsep : f.Separable) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L))) =
      (normalizedFactors f).card := by
  rw [card_frobeniusCycles f L hf]
  exact Multiset.toFinset_card_of_nodup
    ((squarefree_iff_nodup_normalizedFactors hf).mp hsep.squarefree)

end ChowlaAndTwinPrimeOverFqT
