module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.RRspace.Basic
public import LeanEval.Chowla.ChowlaDraft.ValuationFiltrationBasis

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pole bases for one-point Riemann–Roch spaces

For a degree-one place `P`, the Riemann–Roch space of `a•P` has a basis with distinct integral pole orders (`exists_bombieri_pole_basis`), used in Bombieri's construction.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- A nonzero function with no poles away from P cannot vanish at P. -/
theorem one_le_placeValuation_of_mem_one_point (P : PlaceA k K) (a : ℤ)
    {f : K} (hf : f≠0) (hmem : f∈RRspace k K (Finsupp.single P a)) :
    1≤ placeValuation k K P f := by
  by_contra h
  have hlt : placeValuation k K P f<1 := lt_of_not_ge h
  have hbound : placeValuation k K P f≤ exp (-1 : ℤ) := by
    have he : placeValuation k K P f<1 ↔ placeValuation k K P f≤ exp (-1 : ℤ) := by
      simpa only [neg_zero,exp_zero,one_mul,zero_sub] using
        exp_neg_mul_lt_one_iff_le (placeValuation k K P f) 0
    exact he.mp hlt
  have hneg : deg k K (Finsupp.single P (-1 : ℤ))<0 := by
    rw [deg_single]
    have hp := placeDegree_pos k K P
    omega
  have hm : f∈RRspace k K (Finsupp.single P (-1 : ℤ)) := by
    intro Q
    by_cases hQP : Q=P
    · subst Q; simpa only [Finsupp.single_eq_same] using hbound
    · simpa only [Finsupp.single_eq_of_ne hQP] using hmem Q
  rw [RRspace_neg_deg k K hneg] at hm
  exact hf ((Submodule.mem_bot k).mp hm)

/-- Actual one-place Riemann–Roch spaces have a basis with distinct integral pole orders
at a rational place. Every basis vector is regular at all other places. -/
theorem exists_bombieri_pole_basis (P : PlaceA k K) (hP : placeDegree k K P=1) (a : ℕ) :
    ∃ (b : Module.Basis (Fin (ell k K (Finsupp.single P (a : ℤ)))) k
        (RRspace k K (Finsupp.single P (a : ℤ))))
      (order : Fin (ell k K (Finsupp.single P (a : ℤ))) → ℤ),
      Function.Injective order ∧ (∀ i, 0≤ order i ∧ order i≤ a) ∧
      (∀ i, placeValuation k K P (b i : K)=exp (order i)) ∧
      (∀ i Q, Q≠P → placeValuation k K Q (b i : K)≤1) := by
  let R := RRspace k K (Finsupp.single P (a : ℤ))
  let D : ℕ → DivisorA k K := fun j => Finsupp.single P ((j : ℤ)-1)
  let V : ℕ → Submodule k R := fun j => (RRspace k K (D j)).comap R.subtype
  have hD {i j : ℕ} (hij : i≤ j) : D i≤ D j := by
    intro Q
    dsimp [D]
    by_cases hQ : Q=P
    · subst Q; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hQ]
  have hDa : D (a+1)=Finsupp.single P (a : ℤ) := by
    dsimp [D]
    congr 1
    omega
  have hzero : V 0=⊥ := by
    have hz : RRspace k K (D 0)=⊥ := RRspace_neg_deg k K (by
      change deg k K (Finsupp.single P (-1 : ℤ))<0
      rw [deg_single,hP]
      norm_num)
    dsimp [V]
    rw [hz]
    exact LinearMap.ker_eq_bot.mpr R.subtype_injective
  have htop : V (a+1)=⊤ := by
    dsimp [V]
    rw [hDa]
    exact Submodule.comap_subtype_self R
  have hdimV (j : ℕ) (hj : j≤ a+1) : Module.finrank k (V j)=ell k K (D j) := by
    have hle : RRspace k K (D j)≤ R := by
      dsimp [R]
      rw [←hDa]
      exact RRspace_mono k K (hD hj)
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hmono : ∀ j< a+1, V j≤ V (j+1) := by
    intro j hj
    exact Submodule.comap_mono (RRspace_mono k K (hD (by omega)))
  have hdim : ∀ j< a+1, Module.finrank k (V (j+1))≤ Module.finrank k (V j)+1 := by
    intro j hj
    rw [hdimV (j+1) (by omega),hdimV j (by omega)]
    have he : D (j+1)=D j+Finsupp.single P 1 := by
      dsimp [D]
      rw [←Finsupp.single_add]
      congr 1
      omega
    have hdiff := finrankRRspaceDiff_single_one_le k K (D j) P
    rw [hP,←he] at hdiff
    have hsum := finrankRRspaceDiff_add_ell k K (hD (i := j) (j := j+1) (by omega))
    omega
  have hmem : ∀ j≤ a+1, ∀ x : R,
      x∈V j ↔ placeValuation k K P (x : K)≤ exp ((j : ℤ)-1) := by
    intro j hj x
    constructor
    · intro hx
      change memRRspace k K (D j) (x : K) at hx
      simpa [D] using hx P
    · intro hx
      change memRRspace k K (D j) (x : K)
      intro Q
      by_cases hQP : Q=P
      · subst Q; simpa [D] using hx
      · have hh := x.property Q
        simpa [R,D,Finsupp.single_eq_of_ne hQP] using hh
  obtain ⟨b,order,hinj,horder,hval⟩ := exists_basis_distinct_valuation_of_filtration
    (placeValuation k K P) R V (a+1) hzero htop hmono hdim hmem
  refine ⟨b,order,hinj,?_,hval,?_⟩
  · intro i
    have hi := horder i
    exact ⟨hi.1,by omega⟩
  · intro i Q hQP
    have hh := (b i).property Q
    change placeValuation k K Q (b i : K)≤
      exp ((Finsupp.single P (a : ℤ)) Q) at hh
    rw [Finsupp.single_eq_of_ne hQP,exp_zero] at hh
    exact hh

end
end ChowlaAndTwinPrimeOverFqT
