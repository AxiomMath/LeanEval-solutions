module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterCommutatorGridAction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterAffineFiniteOrbits
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BasisConjugatingPeriodicTransport
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterRankTwoPeripheralReduction

@[expose] public section

/-! Periodic conjugacy for the actual sister monodromy is peripheral. -/

namespace Submission.SisterPeriodicConjugacyPeripheral

open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy
open Submission.SisterCommutatorGridAction
open Submission.SisterMonodromyAperiodic
open Submission.SisterAffineFiniteOrbits
open Submission.FreeGroupPeripheralProjection
open Submission.SisterRankTwoPeripheralReduction

/-- A fixed element of a positive inner-twisted monodromy power is peripheral. -/
theorem peripheral_of_twisted_fixed (d : ℕ) (hd : 0 < d) (g x : FibreGroup)
    (hx : (MulAut.conj g * sisterMonodromyAut ^ d) x = x) :
    ∃ n : ℤ, IsConj x (peripheral ^ n) := by
  have hc : IsConj ((sisterMonodromyAut ^ d) x) x := isConj_iff.mpr ⟨g, hx⟩
  have he := exponent_eq_zero_of_periodic_conjugacy hd x hc
  let y : fibreExponent.ker := ⟨x, by
    apply Multiplicative.toAdd.injective
    exact he⟩
  obtain ⟨t, ht⟩ := exists_peripheral_conjugator d
  let σ := affineEquiv d (fibreExponent (g*t)).toAdd
  let φ := kernelAut (MulAut.conj g * sisterMonodromyAut ^ d)
  have hφ (v : Fin 2 → ℤ) :
      IsConj (φ (latticeBasisEquiv (FreeGroup.of v)))
        (latticeBasisEquiv (FreeGroup.of (σ v))) := by
    exact twisted_basis_conjugacy d g t ht v
  have hy : φ y = y := Subtype.ext hx
  obtain ⟨v, n, hn⟩ := isConj_basis_zpow_of_conjugating_equiv latticeBasisEquiv σ φ hφ
    (fun S hS => card_le_one d hd _ S hS) y (by rw [hy]; exact IsConj.refl y)
  have hambient : IsConj x ((↑(latticeBasisEquiv (FreeGroup.of v)) : FibreGroup)^n) := by
    simpa only [map_zpow, Subgroup.subtype_apply] using fibreExponent.ker.subtype.map_isConj hn
  exact ⟨n, hambient.trans (basis_zpow_peripheral v n)⟩

/-- The exact periodic-conjugacy input for the rank-two invariant-subgroup argument. -/
theorem periodicConjugacyPeripheral : PeriodicConjugacyPeripheral := by
  intro d hd x hx
  obtain ⟨g, hg⟩ := isConj_iff.mp hx
  exact peripheral_of_twisted_fixed d hd g x hg

/-- Reversal-periodic conjugacy is also peripheral, by taking the square. -/
theorem peripheral_of_periodic_or_inverse (d : ℕ) (hd : 0 < d) (x : FibreGroup)
    (hx : IsConj ((sisterMonodromyAut ^ d) x) x ∨
      IsConj ((sisterMonodromyAut ^ d) x) x⁻¹) :
    ∃ n : ℤ, IsConj x (peripheral ^ n) := by
  have h := automorphism_square_periodic (sisterMonodromyAut ^ d) x hx
  have hh : IsConj ((sisterMonodromyAut ^ (d+d)) x) x := by
    simpa only [pow_two, ← pow_add] using h
  exact periodicConjugacyPeripheral (d+d) (by omega) x hh

/-- Explicit conjugator form, including the inversion alternative. -/
theorem exists_peripheral_power (d : ℕ) (hd : 0 < d) (x g : FibreGroup)
    (hx : (sisterMonodromyAut ^ d) x = g*x*g⁻¹ ∨
      (sisterMonodromyAut ^ d) x = g*x⁻¹*g⁻¹) :
    ∃ h : FibreGroup, ∃ n : ℤ, x = h * peripheral ^ n * h⁻¹ := by
  have hc : IsConj ((sisterMonodromyAut ^ d) x) x ∨
      IsConj ((sisterMonodromyAut ^ d) x) x⁻¹ := by
    rcases hx with hx | hx
    · exact Or.inl (IsConj.symm (isConj_iff.mpr ⟨g, hx.symm⟩))
    · exact Or.inr (IsConj.symm (isConj_iff.mpr ⟨g, hx.symm⟩))
  obtain ⟨n, hn⟩ := peripheral_of_periodic_or_inverse d hd x hc
  obtain ⟨h, hh⟩ := isConj_iff.mp hn.symm
  exact ⟨h, n, hh.symm⟩

end Submission.SisterPeriodicConjugacyPeripheral
