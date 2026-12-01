module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Link

/-! SUB-LEMMA 4 (skeleton): small field, by induction on `n` (via sub-lemmas 1, 2) from base cases
plus character-theoretic / computational input. -/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for `PΩ⁻_{2n}(K)` with `n ≥ 4` and `|K| < 4n`. -/
theorem ore_POmegaMinus_smallField (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hq : Nat.card K < 4 * n)
    [Finite (StatedProj (StatedOmega (StatedQuadMinus n K b c)))]
    [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c)))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadMinus n K b c)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ := by
  exact OmegaMinus.proj_of_commModScalar n hn K b c
    (OmegaMinus.commModScalar_all (n - 1) (by omega) K b c hbc)

end CFSG.LeanEval.Ore
