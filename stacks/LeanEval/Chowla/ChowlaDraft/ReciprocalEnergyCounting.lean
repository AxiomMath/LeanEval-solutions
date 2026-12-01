module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ReciprocalFourthMoment
public import LeanEval.Chowla.ChowlaDraft.SquareRootBallPartition

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Additive energy as a pair count

Finite additive energy of a map `b : Y → R` written as a count of pairs, as a sum of squares of representation numbers, and bounded via fibre bounds.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section

variable {R X Y : Type*} [CommRing R] [Fintype Y]

/-- Ordered pairs producing a specified additive sum. -/
def finiteAdditivePairCount (b : Y → R) (a : R) : ℕ :=
  Nat.card {xy : Y × Y // b xy.1+b xy.2=a}

/-- Tuple energy equals the cardinality of the corresponding pair-of-pairs carrier. -/
theorem finiteAdditiveEnergy_eq_card_pairs (b : Y → R) :
    finiteAdditiveEnergy b =
      Nat.card {uv : (Y × Y) × (Y × Y) // b uv.1.1+b uv.1.2=b uv.2.1+b uv.2.2} := by
  let e := (finTwoArrowEquiv Y).prodCongr (finTwoArrowEquiv Y)
  have he : ∀ uv : (Fin 2 → Y) × (Fin 2 → Y),
      ((∑ i, b (uv.1 i))=∑ i, b (uv.2 i)) ↔
        b (e uv).1.1+b (e uv).1.2=b (e uv).2.1+b (e uv).2.2 := by
    intro uv
    simp [e,finTwoArrowEquiv,Fin.sum_univ_two]
  unfold finiteAdditiveEnergy
  rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.subtypeEquiv he)

/-- Energy is the sum, over ordered pairs, of the size of their additive-sum fiber. -/
theorem finiteAdditiveEnergy_eq_sum_pairCount (b : Y → R) :
    finiteAdditiveEnergy b = ∑ xy : Y × Y, finiteAdditivePairCount b (b xy.1+b xy.2) := by
  rw [finiteAdditiveEnergy_eq_card_pairs,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun xy uv : Y × Y => b xy.1+b xy.2=b uv.1+b uv.2)),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro xy _
  unfold finiteAdditivePairCount
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun uv => eq_comm))

/-- The exact second moment of additive pair counts. -/
theorem finiteAdditiveEnergy_eq_sum_sq [Fintype R] (b : Y → R) :
    finiteAdditiveEnergy b = ∑ a : R, finiteAdditivePairCount b a^2 := by
  rw [finiteAdditiveEnergy_eq_sum_pairCount,
    ←Finset.sum_fiberwise' Finset.univ (fun xy : Y × Y => b xy.1+b xy.2)
      (finiteAdditivePairCount b)]
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [finiteAdditivePairCount,Nat.card_eq_fintype_card,Fintype.card_subtype,pow_two,Nat.cast_id]

/-- A bound on the fibers of `b` bounds every pair-sum fiber. -/
theorem finiteAdditivePairCount_le_of_fiber_bound (b : Y → R) (L : ℕ)
    (hL : ∀ a : R, Nat.card {y : Y // b y=a}≤ L) (a : R) :
    finiteAdditivePairCount b a≤ Nat.card Y*L := by
  let S := {xy : Y × Y // b xy.1+b xy.2=a}
  apply card_le_card_mul_of_fiber_le (fun xy : S => xy.val.1) L
  intro x
  let f : {xy : S // xy.val.1=x} → {y : Y // b y=a-b x} := fun xy => ⟨xy.val.val.2,by
    apply eq_sub_iff_add_eq.mpr
    have hh := xy.val.property
    rw [xy.property] at hh
    simpa only [add_comm] using hh⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext (u.property.trans v.property.symm)
    exact congrArg (fun z : {y : Y // b y=a-b x} => z.val) huv
  exact (Nat.card_le_card_of_injective f hf).trans (hL _)

/-- Maximum residue multiplicity controls additive energy, including empty indices. -/
theorem finiteAdditiveEnergy_le_card_cube_mul (b : Y → R) (L : ℕ)
    (hL : ∀ a : R, Nat.card {y : Y // b y=a}≤ L) :
    finiteAdditiveEnergy b≤(Nat.card Y)^3*L := by
  rw [finiteAdditiveEnergy_eq_sum_pairCount]
  calc
    _ ≤ ∑ _xy : Y × Y, Nat.card Y*L :=
      Finset.sum_le_sum (fun xy _ => finiteAdditivePairCount_le_of_fiber_bound b L hL _)
    _ = (Nat.card Y)^3*L := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.card_prod,Nat.cast_id]
      ring

end
end ChowlaAndTwinPrimeOverFqT
