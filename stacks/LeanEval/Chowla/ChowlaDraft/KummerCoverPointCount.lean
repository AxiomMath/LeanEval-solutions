module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BombieriPointCount
public import LeanEval.Chowla.ChowlaDraft.KummerCoverPolarDegree
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceConstants

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Rational places of a Kummer cover

Genus allowance and a twist-uniform bound on the number of rational places of the Kummer cover.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero Classical
noncomputable section
namespace KummerCoverData
variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] (D : KummerCoverData k ι)

/-- A natural-valued genus allowance, independent of the scalar twist. -/
def genusAllowance : ℕ := D.m^2*(∑ i, D.exponent i)+1

omit [Finite k] in
/-- The genus of the Kummer cover is at most the allowance `m^2 * (∑ exponents) + 1`. -/
theorem genus_le_allowance [IsFullConstantField k (KummerCover D)] :
    genus k (KummerCover D) ≤ D.genusAllowance := by
  apply Int.ofNat_le.mp
  have h := D.genus_le
  simp only [genusAllowance, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  have hm : (0 : ℤ)≤ D.m := Nat.cast_nonneg _
  omega

/-- The actual rational-place count obeys a twist-uniform bound. Nonempty sets supply
full constants through their rational place; empty sets require no such hypothesis. -/
theorem card_rational_places_le (p n : ℕ)
    [ExpChar k p] [ExpChar (KummerCover D) p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (D.genusAllowance+2)^2< p^n)
    (T : Finset (PlaceA k (KummerCover D)))
    (hT : ∀ P∈T, placeDegree k (KummerCover D) P=1) :
    T.card ≤ Nat.card k+(2*D.genusAllowance+1)*(p^n) := by
  classical
  by_cases he : T=∅
  · simp [he]
  obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have : IsFullConstantField k (KummerCover D) :=
    isFullConstantField_of_rational_place k (KummerCover D) P (hT P hP)
  have hg := D.genus_le_allowance
  have hr' : (genus k (KummerCover D)+2)^2< p^n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right hg 2) 2) hr
  have h := bombieri_card_rational_places_le k (KummerCover D) p n hcard hr' T hT
  exact h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) 1)) _)

/-- Under the same threshold, the actual set of rational places is finite. -/
theorem finite_rational_places (p n : ℕ)
    [ExpChar k p] [ExpChar (KummerCover D) p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (D.genusAllowance+2)^2< p^n) :
    {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.Finite := by
  by_contra hfin
  obtain ⟨U,hU,hUf,hUc⟩ := Set.Infinite.exists_subset_ncard_eq hfin
    (Nat.card k+(2*D.genusAllowance+1)*(p^n)+1)
  have h := D.card_rational_places_le p n hcard hr hUf.toFinset
    (fun P hP => hU (hUf.mem_toFinset.mp hP))
  rw [←Set.ncard_eq_toFinset_card U hUf,hUc] at h
  omega

/-- The genuine set of all rational places satisfies the uniform numerical bound. -/
theorem ncard_rational_places_le (p n : ℕ)
    [ExpChar k p] [ExpChar (KummerCover D) p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (D.genusAllowance+2)^2< p^n) :
    {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.ncard ≤
      Nat.card k+(2*D.genusAllowance+1)*(p^n) := by
  have hs := D.finite_rational_places p n hcard hr
  rw [Set.ncard_eq_toFinset_card _ hs]
  exact D.card_rational_places_le p n hcard hr hs.toFinset
    (fun P hP => hs.mem_toFinset.mp hP)

end KummerCoverData
end
end ChowlaAndTwinPrimeOverFqT
