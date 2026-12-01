module

public import LeanEval.Ore.Sporadic.BD.P3A.SideRel
public import LeanEval.Ore.Sporadic.BD.P3A.SideTree
public import LeanEval.Ore.Sporadic.BD.P3A.SideZ0
public import LeanEval.Ore.Sporadic.BD.P3A.SideTau
public import LeanEval.Ore.Sporadic.BD.P3A.ZBFacts

/-!
# P3A: the B-side data, assembled

`side_data` for `s0 = regS 37`, `C = regS 110`, `D = regS 161`, `z0 = regS 1125`, from
`s0_facts` (`S0Facts`), `reg1125_isConj_zB` (`ZBFacts`) and the open pieces `side_rel`,
`side_tree`, `side_z0`, `side_tau` (one file each).
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000

/-- **The B-side data** of P3A. -/
theorem side_data : ∃ s0 C D z0 τ : CFSG.Blueprint.NativeSporadic.B, KernelFacts s0 C D z0 ∧ TauFacts s0 C D τ ∧
    IsConj z0 CFSG.LeanEval.Ore.Sporadic.Local.BA.zB := by
  obtain ⟨τ, hτ⟩ := side_tau
  exact ⟨regS 37, regS 110, regS 161, regS 1125, τ,
    kernelFacts_of s0_facts side_rel side_tree side_z0, hτ, reg1125_isConj_zB⟩

end CFSG.HardMathSupport.Dickson.I271
