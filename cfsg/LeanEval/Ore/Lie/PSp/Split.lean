module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.PSL.Two
public import LeanEval.Ore.Lie.PSp.One
public import LeanEval.Ore.Lie.PSp.LargeBorel
public import LeanEval.Ore.Lie.PSp.SmallWire
public import LeanEval.Ore.Lie.PSp.Four

/-!
# Ore for `PSp`: sub-statements

Sub-lemmas for `ore_PSp` (all proved; see `Lie/PSp.lean` for the assembly).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- `PSp_2(K) ≅ PSL_2(K)`: the case `n = 1`. Reduce to `ore_PSL_two` via `Sp_2 = SL_2`
(`fromBlocks 0 1 (-1) 0` is the standard symplectic form on `K²`). -/
theorem ore_PSp_one (K : Type) [Field K] [Finite K]
    [Finite (StatedProj (StatedSp 1 K))] [IsSimpleGroup (StatedProj (StatedSp 1 K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSp 1 K))) :
    commutatorSet (StatedProj (StatedSp 1 K)) = Set.univ := by
  let φ := PSpOne.pslEquiv K
  haveI : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) := φ.isSimpleGroup
  exact commutatorSet_eq_univ_of_mulEquiv φ.symm
    (ore_PSL_two K (not_isMulCommutative_of_mulEquiv φ.symm hnc))

/-- Large field (Ellers–Gordeev Gauss decomposition + regular split torus element):
`|K| ≥ 2n + 2`, `n ≥ 2`. -/
theorem ore_PSp_largeField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 2 ≤ n)
    (hK : 2 * n + 2 ≤ Nat.card K)
    [Finite (StatedProj (StatedSp n K))] [IsSimpleGroup (StatedProj (StatedSp n K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSp n K))) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ := by
  exact PSpTorus.ore_PSp_core' hK

/-- Small field (LOST §§3–5, Gow / Ellers–Gordeev inductions via Levi / orthogonal
decompositions): `n ≥ 2`, `|K| ≤ 2n + 1`. -/
theorem ore_PSp_smallField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 2 ≤ n)
    (hK : Nat.card K ≤ 2 * n + 1)
    [Finite (StatedProj (StatedSp n K))] [IsSimpleGroup (StatedProj (StatedSp n K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSp n K))) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ := by
  by_cases h3 : 3 ≤ n
  · exact commutatorSet_PSp_of_key (key_ge3 h3)
  · have hn2 : n = 2 := by omega
    subst hn2
    by_cases hK2 : Nat.card K = 2
    · exact (not_simple_PSp_four_two K hK2 ‹_›).elim
    · have : 2 ≤ Nat.card K := by
        have := Finite.one_lt_card (α := K)
        omega
      exact ore_PSp_four K (by omega) (by omega) hnc

end CFSG.LeanEval.Ore
