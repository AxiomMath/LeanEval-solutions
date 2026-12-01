module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaMinus.Tri
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Inputs

/-!
# `PΩ⁻_{2n}(K)`, large fields

Ellers–Gordeev with a regular split torus element in the Levi subgroup (`POmegaMinus.Tri`,
`POmegaMinus.LeviEG`).
-/

public section

namespace CFSG.LeanEval.Ore

open OmegaMinus

open CFSG.Open in
/-- Ore for `PΩ⁻_{2n}(K)`, large field: Ellers–Gordeev with a regular split torus element. -/
theorem ore_POmegaMinus_largeField (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hq : 4 * n ≤ Nat.card K)
    [Finite (StatedProj (StatedOmega (StatedQuadMinus n K b c)))]
    [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c)))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadMinus n K b c)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ := by
  exact OmegaMinus.omegaMinus_levi_largeField' n (by omega) b c hbc hq
    (OmegaMinus.omegaMinus_full_one b c hbc)
    (fun m hm M hM h => OmegaMinus.omegaMinus_hS b c hbc m hm M hM h)
    (fun m hm hq' {w₁ w₂} h₁ h₂ hneg => OmegaMinus.omegaMinus_negBlock b c hbc m hm hq' h₁ h₂ hneg)

end CFSG.LeanEval.Ore
