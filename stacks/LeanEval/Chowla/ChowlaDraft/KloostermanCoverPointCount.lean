module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierPolarDegree
public import LeanEval.Chowla.ChowlaDraft.BombieriPointCount
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceConstants

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Rational places of the Kloosterman cover

Uniform bound on the number of rational places of the Kloosterman cover (`kloostermanCover_rational_places_bound`), independent of the constant twist.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc Classical
noncomputable section

/-- Every actual constant-twisted Kloosterman cover has a uniform rational-place bound.
A full constant field is derived from a rational place when one exists. -/
theorem kloostermanCover_rational_places_bound
    {k : Type*} [Field k] [Finite k] (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (a b c : k) [NeZero a] (hcard : Nat.card k=p^n*p^n) (hr : (2*p^2+3)^2< p^n) :
    {R : PlaceA k (KloostermanCover p a b c) |
      placeDegree k (KloostermanCover p a b c) R=1}.Finite ∧
    {R : PlaceA k (KloostermanCover p a b c) |
      placeDegree k (KloostermanCover p a b c) R=1}.ncard≤ Nat.card k+(4*p^2+3)*(p^n) := by
  let L := KloostermanCover p a b c
  let S := {R : PlaceA k L | placeDegree k L R=1}
  by_cases he : S=∅
  · change S.Finite ∧ S.ncard≤_
    simp [he]
  · obtain ⟨P,hP⟩ := Set.nonempty_iff_ne_empty.mpr he
    let _ : ExpChar L p := ExpChar.of_injective_algebraMap' k p
    let _ : IsFullConstantField k L := isFullConstantField_of_rational_place k L P hP
    have hg := kloostermanCover_genus_le p a b c
    have hgN : genus k L≤2*p^2+1 := by
      apply Int.ofNat_le.mp
      push_cast
      change (genus k (KloostermanCover p a b c) : ℤ)≤2*(p : ℤ)^2+1
      linarith [Int.natCast_nonneg p]
    have hthresh : (genus k L+2)^2< p^n := by nlinarith
    refine ⟨bombieri_finite_rational_places k L p n hcard hthresh,?_⟩
    have hn := bombieri_ncard_rational_places_le k L p n hcard hthresh
    exact hn.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (p^n) (by omega)) _)

end
end ChowlaAndTwinPrimeOverFqT
