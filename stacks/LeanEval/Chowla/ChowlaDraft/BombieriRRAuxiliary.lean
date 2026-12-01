module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BombieriAuxiliaryAlgebra
public import LeanEval.Chowla.ChowlaDraft.BombieriPoleBasis
public import LeanEval.Chowla.ChowlaDraft.FrobeniusLinearIndependence
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.RRspace.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bombieri's auxiliary function in Riemann–Roch spaces

Shows the matrix auxiliary function lies in an explicit one-point Riemann–Roch space (pole allowance `Qa + rb`), and chooses coefficients to get a nonzero function `bombieri_RR_auxiliary` with the required coefficient bands.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero BigOperators Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- Taking a power multiplies the actual one-point RR pole allowance. -/
theorem pow_mem_one_point_RRspace (P : PlaceA k K) (a m : ℕ) {f : K}
    (hf : f∈RRspace k K (Finsupp.single P (a : ℤ))) :
    f^m∈RRspace k K (Finsupp.single P ((m*a : ℕ) : ℤ)) := by
  have h := memRRspace.pow_mem (k := k) (K := K) hf m
  change memRRspace k K (Finsupp.single P ((m*a : ℕ) : ℤ)) (f^m)
  simpa only [Finsupp.smul_single, nsmul_eq_mul, Nat.cast_mul] using h

/-- A coefficient row of Frobenius powers belongs to the actual one-point RR space. -/
theorem frobenius_row_mem_one_point_RRspace {κ : Type*} [Fintype κ]
    (P : PlaceA k K) (b r : ℕ) (h : κ → K) (c : κ → k)
    (hh : ∀ j, h j∈RRspace k K (Finsupp.single P (b : ℤ))) :
    (∑ j, c j • h j^r)∈RRspace k K (Finsupp.single P ((r*b : ℕ) : ℤ)) := by
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (pow_mem_one_point_RRspace k K P b r (hh j)))

/-- The pole allowance of the actual matrix auxiliary function is Qa+rb. -/
theorem matrix_auxiliary_mem_one_point_RRspace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : PlaceA k K) (a b Q r : ℕ) (f : ι → K) (h : κ → K) (c : ι → κ → k)
    (hf : ∀ i, f i∈RRspace k K (Finsupp.single P (a : ℤ)))
    (hh : ∀ j, h j∈RRspace k K (Finsupp.single P (b : ℤ))) :
    (∑ i, f i^Q*(∑ j, c i j • h j^r))∈
      RRspace k K (Finsupp.single P ((Q*a+r*b : ℕ) : ℤ)) := by
  apply Submodule.sum_mem
  intro i _
  have ht := memRRspace.mul_mem (k := k) (K := K)
    (pow_mem_one_point_RRspace k K P a Q (hf i))
    (frobenius_row_mem_one_point_RRspace k K P b r h (c i) hh)
  change memRRspace k K (Finsupp.single P ((Q*a+r*b : ℕ) : ℤ)) _
  simpa only [←Finsupp.single_add, Nat.cast_add] using ht

/-- Actual RR membership supplies both coefficient bands, hence noncancellation and
an explicit nonzero Frobenius root for the finite-field auxiliary function. -/
theorem bombieri_RR_auxiliary {ι κ : Type*} [Fintype ι] [Fintype κ] [Finite k]
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (P : PlaceA k K) (a b : ℕ) (hb : b< p^n)
    (f : ι → K) (h : κ → K) (c : ι → κ → k)
    (hfmem : ∀ i, f i∈RRspace k K (Finsupp.single P (a : ℤ)))
    (hhmem : ∀ j, h j∈RRspace k K (Finsupp.single P (b : ℤ)))
    (hh : LinearIndependent k h) (hc : ∃ i j, c i j≠0)
    (order : ι → ℤ) (hinj : Function.Injective order)
    (hfval : ∀ i, placeValuation k K P (f i)=exp (order i)) :
    (∀ i, (∑ j, c i j • h j^(p^n))∈
      RRspace k K (Finsupp.single P ((p^n*b : ℕ) : ℤ))) ∧
    (∑ i, f i^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))≠0 ∧
    (∑ i, f i^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))∈
      RRspace k K (Finsupp.single P ((p^n*p^n*a+p^n*b : ℕ) : ℤ)) ∧
    (∑ i, f i^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))=
      (∑ i, f i^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*h j))^(p^n) ∧
    (∑ i, f i^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*h j))≠0 := by
  have hrows := fun i => frobenius_row_mem_one_point_RRspace k K P b (p^n) h (c i) hhmem
  have hr : 0< p^n := lt_of_le_of_lt (Nat.zero_le b) hb
  have hW : ((p^n*b : ℕ) : ℤ)<((p^n*p^n : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hb hr
  have hne := frobenius_matrix_auxiliary_ne_zero p n (placeValuation k K P)
    f h c hh hc order hinj hfval hW (fun i hi =>
      ⟨one_le_placeValuation_of_mem_one_point k K P (p^n*b) hi (hrows i), by
        simpa only [Finsupp.single_eq_same] using hrows i P⟩)
  have he := finiteField_frobenius_matrix_auxiliary_power p n hcard f h c
  refine ⟨hrows,hne,matrix_auxiliary_mem_one_point_RRspace k K P a b
    (p^n*p^n) (p^n) f h c hfmem hhmem,he,?_⟩
  intro hz
  apply hne
  rw [he,hz,zero_pow (Nat.ne_of_gt hr)]

/-- Choose the actual distinct-pole basis before choosing the coefficient matrix. -/
theorem exists_bombieri_RR_auxiliary_basis {κ : Type*} [Fintype κ] [Finite k]
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (P : PlaceA k K) (hP : placeDegree k K P=1)
    (a b : ℕ) (hb : b< p^n) (h : κ → K)
    (hhmem : ∀ j, h j∈RRspace k K (Finsupp.single P (b : ℤ)))
    (hh : LinearIndependent k h) :
    ∃ f : Module.Basis (Fin (ell k K (Finsupp.single P (a : ℤ)))) k
        (RRspace k K (Finsupp.single P (a : ℤ))),
    ∀ c : Fin (ell k K (Finsupp.single P (a : ℤ))) → κ → k,
      (∃ i j, c i j≠0) →
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))≠0 ∧
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))∈
        RRspace k K (Finsupp.single P ((p^n*p^n*a+p^n*b : ℕ) : ℤ)) ∧
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • h j^(p^n)))=
        (∑ i, (f i : K)^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*h j))^(p^n) ∧
      (∑ i, (f i : K)^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*h j))≠0 := by
  obtain ⟨f,order,hinj,_horder,hfval,_haway⟩ := exists_bombieri_pole_basis k K P hP a
  refine ⟨f,fun c hc => ?_⟩
  exact (bombieri_RR_auxiliary k K p n hcard P a b hb (fun i => (f i : K)) h c
    (fun i => (f i).property) hhmem hh hc order hinj hfval).2

/-- Both finite-dimensional RR bases can be chosen before the nonzero matrix. -/
theorem exists_bombieri_RR_auxiliary_bases [Finite k]
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (P : PlaceA k K) (hP : placeDegree k K P=1)
    (a b : ℕ) (hb : b< p^n) :
    ∃ (f : Module.Basis (Fin (ell k K (Finsupp.single P (a : ℤ)))) k
        (RRspace k K (Finsupp.single P (a : ℤ))))
      (h : Module.Basis (Fin (ell k K (Finsupp.single P (b : ℤ)))) k
        (RRspace k K (Finsupp.single P (b : ℤ)))),
    ∀ c : Fin (ell k K (Finsupp.single P (a : ℤ))) →
        Fin (ell k K (Finsupp.single P (b : ℤ))) → k,
      (∃ i j, c i j≠0) →
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • (h j : K)^(p^n)))≠0 ∧
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • (h j : K)^(p^n)))∈
        RRspace k K (Finsupp.single P ((p^n*p^n*a+p^n*b : ℕ) : ℤ)) ∧
      (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • (h j : K)^(p^n)))=
        (∑ i, (f i : K)^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*(h j : K)))^(p^n) ∧
      (∑ i, (f i : K)^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*(h j : K)))≠0 := by
  let h := Module.finBasis k (RRspace k K (Finsupp.single P (b : ℤ)))
  have hli : LinearIndependent k (fun j => (h j : K)) :=
    h.linearIndependent.map' (RRspace k K (Finsupp.single P (b : ℤ))).subtype
      (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  obtain ⟨f,hf⟩ := exists_bombieri_RR_auxiliary_basis k K p n hcard P hP a b hb
    (fun j => (h j : K)) (fun j => (h j).property) hli
  exact ⟨f,h,hf⟩

end
end ChowlaAndTwinPrimeOverFqT
