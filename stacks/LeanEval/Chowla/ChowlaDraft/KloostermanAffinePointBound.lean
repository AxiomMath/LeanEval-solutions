module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanAffinePlaces
public import LeanEval.Chowla.ChowlaDraft.KloostermanCoverPointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bound on Kloosterman affine points

Uniform upper bound `kloostermanAffinePoint_card_le` on the number of unit affine Artin–Schreier solutions, via the genus bound for the cover.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- A genuine bound on actual unit affine Artin–Schreier solutions, using their actual cover. -/
theorem kloostermanAffinePoint_card_le
    {k : Type*} [Field k] [Finite k] (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (a b c : k) [NeZero a] (hcard : Nat.card k=p^n*p^n) (hr : (2*p^2+3)^2< p^n) :
    Nat.card (KloostermanAffinePoint k p a b c) ≤ Nat.card k+(4*p^2+3)*(p^n) := by
  obtain ⟨hfin,hbound⟩ := kloostermanCover_rational_places_bound p n a b c hcard hr
  exact (kloostermanAffine_card_le_rational_places k p a b c hfin).trans hbound

end
end ChowlaAndTwinPrimeOverFqT
