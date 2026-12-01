module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import LeanEval.Ore.Lie.PSL.Two
import LeanEval.Ore.Lie.PSL.LargeField
import LeanEval.Ore.Lie.PSL.SmallField

/-!
# Ore's conjecture for `PSL`

Final assembly for `PSL_n(K)` (Mathlib's `Matrix.ProjectiveSpecialLinearGroup`).  Cases:
`n ≤ 1` (trivial group, contradicting non-commutativity), `n = 2` (`PSL.Two`), and `n ≥ 3`
split by field size: `|K| ≥ n + 1` uses a regular torus element and the Gauss decomposition
(`PSL.LargeField`), `|K| ≤ n` uses Thompson's argument (`PSL.SmallField`).
-/

public section

namespace CFSG.LeanEval.Ore

/-- Ore's conjecture for the classical family `PSL`, in its matrix model. -/
theorem ore_PSL (n : ℕ) (K : Type) [Field K] [Finite K]
    [Finite (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)]
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)]
    (hnc : ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)) :
    commutatorSet (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = Set.univ := by
  rcases (show n ≤ 1 ∨ n = 2 ∨ 3 ≤ n by omega) with hn | rfl | hn
  · exfalso
    refine hnc ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have : Subsingleton (Matrix.SpecialLinearGroup (Fin n) K) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      ext i j
      interval_cases n
      · exact i.elim0
      · have hx := x.2
        have hy := y.2
        rw [Matrix.det_fin_one] at hx hy
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst hi hj
        rw [hx, hy]
    rw [Subsingleton.elim a b]
  · exact ore_PSL_two K hnc
  · rcases le_or_gt (n + 1) (Nat.card K) with hK | hK
    · exact ore_PSL_largeField n K hn hK hnc
    · exact ore_PSL_smallField n K hn (by omega) hnc

end CFSG.LeanEval.Ore
