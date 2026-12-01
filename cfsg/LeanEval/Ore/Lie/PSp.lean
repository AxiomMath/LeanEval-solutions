module

public import CFSG.Open.StatedDefs
import LeanEval.Ore.Lie.PSp.Split

/-!
# Ore's conjecture for `PSp`

Final assembly for the classical family `PSp_n(K)` (matrix model `StatedProj (StatedSp n K)`):
degenerate dimensions (`n = 0`, `n = 1`) are handled directly, and for `n ≥ 2` we split on the
size of the field: large fields (`2n + 2 ≤ |K|`) use the Gauss-decomposition route, small fields
the case analysis in `PSp.Split`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for the classical family `PSp`, in its matrix model. -/
theorem ore_PSp (n : ℕ) (K : Type) [Field K] [Finite K]
    [Finite (StatedProj (StatedSp n K))] [IsSimpleGroup (StatedProj (StatedSp n K))] (hnc : ¬ IsMulCommutative (StatedProj (StatedSp n K))) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · exfalso
      apply hnc
      haveI : Subsingleton (StatedProj (StatedSp 0 K)) := by
        refine ⟨fun a b => ?_⟩
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        congr 1
        refine Subtype.ext (Units.ext (Matrix.ext fun i => ?_))
        rcases i with i | i <;> exact i.elim0
      infer_instance
    · exact ore_PSp_one K hnc
  · by_cases hK : 2 * n + 2 ≤ Nat.card K
    · exact ore_PSp_largeField n K h hK hnc
    · exact ore_PSp_smallField n K h (by omega) hnc

end CFSG.LeanEval.Ore
