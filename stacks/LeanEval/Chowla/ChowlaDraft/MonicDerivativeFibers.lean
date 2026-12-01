import Mathlib
import LeanEval.Chowla.ChowlaDraft.DerivativeFiberCount
import LeanEval.Chowla.ChowlaDraft.FiniteCounting
import LeanEval.Chowla.ChowlaDraft.MonicDerivativeDistribution

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Exact reindexing of a monic polynomial stratum by its derivative fibers. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A chosen monic representative of each realized derivative. -/
noncomputable def monicDerivativeRepresentative (d : ℕ) (v : monicDerivativeSet F d) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} :=
  Classical.choose v.property

@[simp]
theorem derivative_monicDerivativeRepresentative (d : ℕ) (v : monicDerivativeSet F d) :
    derivative (monicDerivativeRepresentative d v : F[X]) = (v : F[X]) :=
  Classical.choose_spec v.property

variable {p : ℕ} [Fact p.Prime]

/-- Reconstruct a monic polynomial from a derivative label and a small `p`-th power. -/
noncomputable def monicDerivativeReconstruct (d : ℕ)
    (x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p)) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} := by
  let r := monicDerivativeRepresentative d x.1
  have hr : (r : F[X]).degree = d := by
    rw [degree_eq_natDegree r.prop.1.ne_zero, r.prop.2]
  have hs : ((x.2 : F[X]) ^ p).degree < (r : F[X]).degree := by
    rw [hr]
    exact (degree_pth_pow_lt_iff (x.2 : F[X]) d).mpr (mem_degreeLT.mp x.2.prop)
  exact ⟨(r : F[X]) + (x.2 : F[X]) ^ p, r.prop.1.add_of_left hs,
    (natDegree_add_eq_left_of_degree_lt hs).trans r.prop.2⟩

@[simp]
theorem monicDerivativeReconstruct_coe (d : ℕ)
    (x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p)) :
    (monicDerivativeReconstruct d x : F[X]) =
      (monicDerivativeRepresentative d x.1 : F[X]) + (x.2 : F[X]) ^ p := rfl

variable [CharP F p]

@[simp]
theorem derivative_monicDerivativeReconstruct (d : ℕ)
    (x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p)) :
    derivative (monicDerivativeReconstruct d x : F[X]) = (x.1 : F[X]) := by
  simp only [monicDerivativeReconstruct_coe, derivative_add,
    derivative_monicDerivativeRepresentative, derivative_pth_pow, add_zero]

variable [Finite F]

/-- Monic polynomials are uniquely parametrized by derivative labels and small roots. -/
noncomputable def monicDerivativeFibersEquiv (d : ℕ) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} ≃
      (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p) :=
  (Equiv.ofBijective (monicDerivativeReconstruct (F := F) (p := p) d) (by
    constructor
    · rintro ⟨v, s⟩ ⟨w, t⟩ h
      have hvw : v = w := by
        apply Subtype.ext
        simpa only [derivative_monicDerivativeReconstruct] using
          congrArg (fun f : {f : F[X] // f.Monic ∧ f.natDegree = d} ↦ derivative (f : F[X])) h
      subst w
      apply congrArg (fun s : degreeLT F ((d + p - 1) / p) ↦
        (⟨v, s⟩ : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p)))
      apply Subtype.ext
      apply frobenius_inj F[X] p
      exact add_left_cancel (congrArg Subtype.val h)
    · intro f
      let v : monicDerivativeSet F d := ⟨derivative (f : F[X]), ⟨f, rfl⟩⟩
      let r := monicDerivativeRepresentative d v
      have hder : derivative (f : F[X]) = derivative (r : F[X]) :=
        (derivative_monicDerivativeRepresentative d v).symm
      obtain ⟨s, hs⟩ := (derivative_eq_iff_exists_add_pth_pow (f : F[X]) (r : F[X])).mp hder
      have hfdeg : (f : F[X]).degree = d := by
        rw [degree_eq_natDegree f.prop.1.ne_zero, f.prop.2]
      have hrdeg : (r : F[X]).degree = d := by
        rw [degree_eq_natDegree r.prop.1.ne_zero, r.prop.2]
      have hsub : ((f : F[X]) - (r : F[X])).degree < d := by
        rw [← hfdeg]
        exact degree_sub_lt_left (hfdeg.trans hrdeg.symm) f.prop.1.ne_zero
          (f.prop.1.trans r.prop.1.symm)
      rw [hs, add_sub_cancel_left] at hsub
      refine ⟨⟨v, ⟨s, mem_degreeLT.mpr ((degree_pth_pow_lt_iff s d).mp hsub)⟩⟩, ?_⟩
      exact Subtype.ext hs.symm)).symm

@[simp]
theorem monicDerivativeFibersEquiv_symm_coe (d : ℕ)
    (x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p)) :
    ((monicDerivativeFibersEquiv (p := p) d).symm x : F[X]) =
      (monicDerivativeRepresentative d x.1 : F[X]) + (x.2 : F[X]) ^ p := rfl

/-- An exact derivative-fiber summation formula, valid also in degree zero. -/
theorem tsum_monicDegree_eq_tsum_derivative_fibers
    {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (d : ℕ) (a : F[X] → A) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a (f : F[X])) =
      ∑' v : monicDerivativeSet F d, ∑' s : degreeLT F ((d + p - 1) / p),
        a ((monicDerivativeRepresentative d v : F[X]) + (s : F[X]) ^ p) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (monicDerivativeSet F d)
  let := Fintype.ofFinite {f : F[X] // f.Monic ∧ f.natDegree = d}
  let := Fintype.ofEquiv (Fin ((d + p - 1) / p) → F)
    (degreeLTEquiv F ((d + p - 1) / p)).toEquiv.symm
  calc
    _ = ∑' x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p),
        a ((monicDerivativeRepresentative d x.1 : F[X]) + (x.2 : F[X]) ^ p) :=
      by
        simpa only [monicDerivativeFibersEquiv_symm_coe] using
          ((monicDerivativeFibersEquiv (F := F) (p := p) d).symm.tsum_eq
            (fun f : {f : F[X] // f.Monic ∧ f.natDegree = d} ↦ a (f : F[X]))).symm
    _ = _ := by
      simpa only [tsum_fintype] using Fintype.sum_sigma
        (fun x : (_v : monicDerivativeSet F d) × degreeLT F ((d + p - 1) / p) ↦
          a ((monicDerivativeRepresentative d x.1 : F[X]) + (x.2 : F[X]) ^ p))

/-- The number of derivative labels times the common fiber size is exactly `q^d`. -/
theorem card_monicDerivativeSet_mul_pow (d : ℕ) :
    Nat.card (monicDerivativeSet F d) * Nat.card F ^ ((d + p - 1) / p) = Nat.card F ^ d := by
  have hcard := Nat.card_congr (monicDerivativeFibersEquiv (F := F) (p := p) d)
  rw [Nat.card_congr (Equiv.sigmaEquivProd (monicDerivativeSet F d)
    (degreeLT F ((d + p - 1) / p))), Nat.card_prod,
    Nat.card_congr (degreeLTEquiv F ((d + p - 1) / p)).toEquiv,
    Nat.card_fun, Nat.card_fin, card_monic_natDegree] at hcard
  exact hcard.symm

end ChowlaAndTwinPrimeOverFqT
