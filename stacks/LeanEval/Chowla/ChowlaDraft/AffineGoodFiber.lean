import Mathlib
import LeanEval.Chowla.ChowlaDraft.GenericAffineGoodFiber

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Möbius sums on good derivative fibers

On a good realized derivative fiber the Möbius product sum satisfies the fixed-overlap character estimate (`norm_tsum_moebius_product_good_fiber_of_decay`), conditionally on the quadratic short character bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A good realized derivative fiber satisfies the fixed-overlap character estimate.
The short-character bound remains an explicit hypothesis, and a zero numerator gives
zero contribution without any residual-degree condition. -/
theorem norm_tsum_moebius_product_good_fiber_of_decay {η β C : ℝ} (hC : 0 ≤ C)
    (hdecay : QuadraticCharacterDecay F η β C) (hp : Odd p)
    (i₀ : ι) (a : ι → F[X]) (P : F[X]) (ha : ∀ i, (a i).Monic) (hP : P.Monic)
    (hcop : ∀ i, IsCoprime P (a i))
    (hinj : Function.Injective (fun i => rationalDerivNumerator (a i) P))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+P.natDegree)
    (v : monicDerivativeSet F d)
    (ht : (fixedOverlapModulus a (fun _ => P)).natDegree ≤ (d+p-1)/p)
    (hm : (∀ i, affineDerivNumerator (a i) P v.val ≠ 0) →
      η*((∏ i, fixedOverlapResidualSupport a (fun _ => P) v.val i).natDegree : ℝ) ≤
        ((d+p-1)/p : ℕ))
    (hgood : ¬ (affineDerivNumerator (a i₀) P v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) P v.val) ∣ P*fixedOverlapModulus a (fun _ => P))) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*P)‖ ≤
        (Nat.card F : ℝ)^(fixedOverlapModulus a (fun _ => P)).natDegree *
          (C*(Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ))) := by
  have hcross : ∀ i j, i ≠ j → derivativeCrossNumerator (a i) P (a j) P ≠ 0 :=
    fun _ _ hij => derivativeCrossNumerator_ne_zero_of_common_modulus hP.ne_zero hinj hij
  exact norm_tsum_moebius_product_good_fiber_generic_of_decay hC hdecay hp
    i₀ a (fun _ => P) ha (fun _ => hP) hcop d hd hgap v
    (fixedOverlapModulus a (fun _ => P)) (monic_fixedOverlapModulus _ _)
    (pairwise_isCoprime_fixedOverlapResidualSupport a (fun _ => P) hcross v.val)
    ((d+p-1)/p) ht (Nat.sub_le _ _) hm hgood

/-- Original fixed good-fiber API with the original short-character prefactor. -/
theorem norm_tsum_moebius_product_good_fiber (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (i₀ : ι) (a : ι → F[X]) (P : F[X]) (ha : ∀ i, (a i).Monic) (hP : P.Monic)
    (hcop : ∀ i, IsCoprime P (a i))
    (hinj : Function.Injective (fun i => rationalDerivNumerator (a i) P))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+P.natDegree)
    (v : monicDerivativeSet F d)
    (ht : (fixedOverlapModulus a (fun _ => P)).natDegree ≤ (d+p-1)/p)
    (hm : (∀ i, affineDerivNumerator (a i) P v.val ≠ 0) →
      η*((∏ i, fixedOverlapResidualSupport a (fun _ => P) v.val i).natDegree : ℝ) ≤
        ((d+p-1)/p : ℕ))
    (hgood : ¬ (affineDerivNumerator (a i₀) P v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) P v.val) ∣ P*fixedOverlapModulus a (fun _ => P))) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*P)‖ ≤
        (Nat.card F : ℝ)^(fixedOverlapModulus a (fun _ => P)).natDegree *
          ((Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ))) := by
  exact norm_tsum_moebius_product_good_fiber_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale) hp
    i₀ a P ha hP hcop hinj d hd hgap v ht hm hgood

end ChowlaAndTwinPrimeOverFqT
