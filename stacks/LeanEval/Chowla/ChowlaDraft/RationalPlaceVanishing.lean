module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BombieriRationalVanishing
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceResidue
public import LeanEval.Chowla.ChowlaDraft.ValuationPowerMultiplicity

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Actual rational coordinate places supply the finite residue needed by Frobenius vanishing. -/
namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero BigOperators Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- A Frobenius matrix relation gives root vanishing at an actual rational coordinate place. -/
theorem rational_place_bombieri_auxiliary_root_vanishes
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p n : ℕ) [ExpChar K p]
    (hcard : Nat.card k=p^n*p^n) (R : PlaceA k K) (hR : placeDegree k K R=1)
    (f : ι → K) (h : κ → K) (c : ι → κ → k)
    (hf : ∀ i, placeValuation k K R (f i)≤1) (hh : ∀ j, placeValuation k K R (h j)≤1)
    (hrel : ∑ i, f i*(∑ j, c i j • h j^(p^n))=0) :
    placeValuation k K R (∑ i, f i^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*h j))<1 := by
  exact bombieri_auxiliary_root_vanishes p n hcard (placeValuation k K R)
    (card_rational_placeValuation_residue k K R hR) f h c hf hh
    (fun i j => placeValuation_algebraMap_le_one k K R (c i j)) hrel

/-- The actual Frobenius auxiliary function has the required multiplicity at a rational place. -/
theorem rational_place_bombieri_auxiliary_multiplicity
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p n : ℕ) [ExpChar K p]
    (hcard : Nat.card k=p^n*p^n) (R : PlaceA k K) (hR : placeDegree k K R=1)
    (f : ι → K) (h : κ → K) (c : ι → κ → k)
    (hf : ∀ i, placeValuation k K R (f i)≤1) (hh : ∀ j, placeValuation k K R (h j)≤1)
    (hrel : ∑ i, f i*(∑ j, c i j • h j^(p^n))=0) :
    placeValuation k K R (∑ i, f i^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))≤
      exp (-((p^n : ℕ) : ℤ)) := by
  rw [finiteField_frobenius_matrix_auxiliary_power p n hcard f h c]
  exact valuation_pow_le_exp_neg_nat (placeValuation k K R)
    (rational_place_bombieri_auxiliary_root_vanishes k K p n hcard R hR f h c hf hh hrel) _

end
end ChowlaAndTwinPrimeOverFqT
