module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BombieriAuxiliaryAlgebra
public import LeanEval.Chowla.ChowlaDraft.FrobeniusResidueVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Vanishing of Bombieri's auxiliary root at rational places

The explicit Frobenius root of the auxiliary function vanishes at each rational place where the original auxiliary function vanishes to high order.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators
/-- The explicit Frobenius root vanishes at a rational place when the original
coefficient matrix belongs to the relation kernel. Rationality is expressed by
actual equality of residue-field and scalar-field cardinalities. -/
theorem bombieri_auxiliary_root_vanishes
    {F K Γ ι κ : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι] [Fintype κ]
    (p n : ℕ) [ExpChar K p] (hcard : Nat.card F=p^n*p^n)
    (v : Valuation K Γ) [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    (hvcard : Nat.card (IsLocalRing.ResidueField v.valuationSubring)=Nat.card F)
    (f : ι → K) (h : κ → K) (c : ι → κ → F)
    (hf : ∀ i, v (f i)≤1) (hh : ∀ j, v (h j)≤1)
    (hc : ∀ i j, v (algebraMap F K (c i j))≤1)
    (hrel : ∑ i, f i*(∑ j, c i j • h j^(p^n))=0) :
    v (∑ i, f i^(p^n)*(∑ j, (algebraMap F K (c i j))^(p^n)*h j))<1 := by
  classical
  have hA (i : ι) : v (∑ j, c i j • h j^(p^n))≤1 := by
    simp only [Algebra.smul_def]
    change (∑ j, algebraMap F K (c i j)*h j^(p^n))∈v.valuationSubring
    exact v.valuationSubring.sum_mem (fun j _ => v.valuationSubring.toSubring.mul_mem (hc i j)
      (v.valuationSubring.toSubring.pow_mem (hh j) _))
  have hv := valuation_frobenius_relation_lt_one v f (fun i => ∑ j, c i j • h j^(p^n))
    hf hA hrel
  rw [hvcard,hcard,finiteField_frobenius_matrix_auxiliary_power p n hcard f h c] at hv
  exact valuation_lt_one_of_pow_lt_one v hv

end ChowlaAndTwinPrimeOverFqT
