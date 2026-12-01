module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DiscriminantSign
public import LeanEval.Chowla.ChowlaDraft.DiscriminantZero
public import LeanEval.Chowla.ChowlaDraft.FrobeniusFactorOrbits
public import LeanEval.Chowla.ChowlaDraft.PermutationSignOrbits
public import LeanEval.Chowla.ChowlaDraft.QuadraticFrobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pellet's formula

Pellet's formula in odd characteristic: for monic `f` over `𝔽_q`, `μ(f) = (-1)^{deg f} χ(disc f)` with `χ` the quadratic character (`pellet_formula`), proved first for separable `f` (`pellet_of_separable`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- Pellet's formula for a monic separable polynomial over an odd finite field. -/
theorem pellet_of_separable (hF : ringChar F ≠ 2) {f : F[X]}
    (hf : f.Monic) (hsep : f.Separable) :
    moebius f = (-1 : ℤ)^f.natDegree * quadraticChar F f.discr := by
  let L := f.SplittingField
  have hs : (f.map (algebraMap F L)).Splits := _root_.Polynomial.SplittingField.splits f
  let : Fact ((f.map (algebraMap F L)).Splits) := ⟨hs⟩
  have hcard : Fintype.card (f.rootSet L) = f.natDegree :=
    _root_.Polynomial.card_rootSet_eq_natDegree hsep hs
  let e : Fin f.natDegree ≃ f.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  let σ := frobeniusRootPerm f L
  let u : ℤˣ := Equiv.Perm.sign σ
  have hact : FiniteField.frobeniusAlgEquivOfAlgebraic F L (discrSqrt e) = u • discrSqrt e := by
    simpa only [u, σ, frobeniusRootPerm, polynomialRootActionHom, MonoidHom.comp_apply] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic F L).map_discrSqrt e
  have hχ : quadraticChar F f.discr = (u : ℤ) :=
    quadraticChar_eq_of_frobenius_eq_smul hF (hf.discrSqrt_sq hsep e)
      (discrSqrt_ne_zero e) u hact
  have hsign : (u : ℤ)*(-1 : ℤ)^(normalizedFactors f).card = (-1 : ℤ)^f.natDegree := by
    have h := sign_int_mul_neg_one_pow_card_sameCycle σ
    rw [card_frobeniusCycles_of_separable f L hf.ne_zero hsep,
      Nat.card_eq_fintype_card, hcard] at h
    exact h
  have hμ : moebius f = (-1 : ℤ)^(normalizedFactors f).card := by
    simpa only [normalizedFactors, Multiset.card_map] using hsep.squarefree.moebius_eq
  have hu : (u : ℤ)*(u : ℤ) = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [hμ, hχ]
  calc
    (-1 : ℤ)^(normalizedFactors f).card =
        ((u : ℤ)*(u : ℤ))*(-1 : ℤ)^(normalizedFactors f).card := by rw [hu, one_mul]
    _ = (u : ℤ)*((u : ℤ)*(-1 : ℤ)^(normalizedFactors f).card) := mul_assoc _ _ _
    _ = (u : ℤ)*(-1 : ℤ)^f.natDegree := by rw [hsign]
    _ = _ := mul_comm _ _

/-- Pellet's formula, including repeated factors and the unit polynomial. -/
theorem pellet_formula (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) :
    moebius f = (-1 : ℤ)^f.natDegree * quadraticChar F f.discr := by
  by_cases hsq : Squarefree f
  · exact pellet_of_separable hF hf (PerfectField.separable_iff_squarefree.mpr hsq)
  · rw [moebius_of_not_squarefree hsq,
      hf.discr_eq_zero_iff_not_squarefree.mpr hsq, quadraticChar_zero, mul_zero]

end ChowlaAndTwinPrimeOverFqT
