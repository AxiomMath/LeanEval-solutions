module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Commutative algebra for the symmetric-power quotient (node AV-E1)

A finite group `G` acting faithfully on a domain `B`, integral over an integrally closed domain
`R`, with `[Frac B : Frac R] = |G|`, is a Galois group of `B / R`: `B^G = R`.
-/

@[expose] public noncomputable section

open Module

namespace KLOS.AV

/-- Field-level criterion: a finite group acting faithfully on a finite extension `L / K` by
`K`-linear field automorphisms with `|G| = [L : K]` is a Galois group. -/
theorem isGaloisGroup_of_card_eq_finrank (G K L : Type*) [Group G] [Finite G] [Field K] [Field L]
    [Algebra K L] [MulSemiringAction G L] [FaithfulSMul G L] [SMulCommClass G K L]
    [FiniteDimensional K L] (h : Nat.card G = finrank K L) : IsGaloisGroup G K L := by
  let F : IntermediateField K L := FixedPoints.intermediateField G
  have hF : IsGaloisGroup G F L := inferInstanceAs (IsGaloisGroup G (FixedPoints.subfield G L) L)
  have h1 : finrank F L = Nat.card G := (IsGaloisGroup.card_eq_finrank G F L).symm
  have h2 : finrank K F * finrank F L = finrank K L := Module.finrank_mul_finrank K F L
  have h3 : finrank K F = 1 := by
    have hpos : 0 < finrank F L := h1 ▸ Nat.card_pos
    rw [← h, ← h1] at h2
    nlinarith
  have h4 : F = ⊥ := IntermediateField.finrank_eq_one_iff.mp h3
  refine { faithful := inferInstance, commutes := inferInstance, isInvariant := ⟨fun x hx => ?_⟩ }
  have : x ∈ F := fun g => hx g
  rw [h4] at this
  exact IntermediateField.mem_bot.mp this

/-- Ring-level criterion: `G` finite acting faithfully on a domain `B` integral over an integrally
closed domain `R` (commuting with `R`), with `|G| = [Frac B : Frac R]`, is a Galois group of
`B / R`. -/
theorem isGaloisGroup_of_card_eq_finrank_fractionRing (G R B K L : Type*) [Group G] [Finite G]
    [CommRing R] [CommRing B] [IsIntegrallyClosed R] [Algebra R B] [Algebra.IsIntegral R B]
    [MulSemiringAction G B] [FaithfulSMul G B] [SMulCommClass G R B]
    [Field K] [Field L] [Algebra K L] [Algebra R K] [Algebra B L] [Algebra R L]
    [IsFractionRing R K] [IsFractionRing B L] [IsScalarTower R K L] [IsScalarTower R B L]
    [MulSemiringAction G L] [SMulDistribClass G B L]
    [FiniteDimensional K L] (h : Nat.card G = finrank K L) : IsGaloisGroup G R B := by
  have : FaithfulSMul G L := IsFractionRing.faithfulSMul G B L
  have : SMulCommClass G K L := IsFractionRing.smulCommClass G R B K L
  have hGKL : IsGaloisGroup G K L := isGaloisGroup_of_card_eq_finrank G K L h
  exact IsGaloisGroup.of_isFractionRing G R B K L

end KLOS.AV

end
