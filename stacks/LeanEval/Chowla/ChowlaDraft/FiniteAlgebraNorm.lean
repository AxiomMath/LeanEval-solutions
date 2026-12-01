module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Norms on finite free algebras

The norm of a product algebra is the product of norms (binary and `Pi` versions), the norm of an element supported at one coordinate, and compatibility of norms with base change.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped TensorProduct
noncomputable section

variable (R : Type*) [CommRing R]

/-- The norm of a binary product is the product of the two norms. -/
theorem norm_prod_algebra (S T : Type*) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Module.Finite R S] [Module.Free R S]
    [Module.Finite R T] [Module.Free R T] (x : S × T) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  simp only [Algebra.norm_apply]
  have h : Algebra.lmul R (S × T) x =
      LinearMap.prodMap (Algebra.lmul R S x.1) (Algebra.lmul R T x.2) := by
    ext <;> rfl
  rw [h, LinearMap.det_prodMap]

/-- Separating one coordinate of a dependent product is an algebra equivalence. -/
def piSplitAtAlgEquiv {ι : Type*} [DecidableEq ι] (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] (i : ι) :
    (∀ j, S j) ≃ₐ[R] S i × (∀ j : {j // j ≠ i}, S j) where
  __ := Equiv.piSplitAt i S
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The norm of an element supported at one product coordinate is the norm at that coordinate. -/
theorem norm_pi_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Finite R (S i)] [∀ i, Module.Free R (S i)] (i : ι) (x : S i) :
    Algebra.norm R (Pi.mulSingle i x) = Algebra.norm R x := by
  let e := piSplitAtAlgEquiv R S i
  have he : e (Pi.mulSingle i x) = (x, 1) := by
    ext j
    · simp [e, piSplitAtAlgEquiv, Equiv.piSplitAt]
    · simp [e, piSplitAtAlgEquiv, Equiv.piSplitAt, Pi.mulSingle_eq_of_ne j.property]
  rw [← Algebra.norm_eq_of_algEquiv e, he, norm_prod_algebra]
  simp

/-- The norm from a finite product of finite free algebras is the product of local norms. -/
theorem norm_pi_algebra {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Finite R (S i)] [∀ i, Module.Free R (S i)] (x : ∀ i, S i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => norm_pi_mulSingle R S i (x i))

/-- Relative norms commute with extension of scalars for finite free algebras. -/
theorem norm_baseChange (S T : Type*) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Module.Finite R S] [Module.Free R S] (x : S) :
    Algebra.norm T (1 ⊗ₜ[R] x : T ⊗[R] S) = algebraMap R T (Algebra.norm R x) := by
  simp only [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange]

end
end ChowlaAndTwinPrimeOverFqT
