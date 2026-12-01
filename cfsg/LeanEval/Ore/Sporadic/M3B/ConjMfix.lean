module

public import LeanEval.Ore.Sporadic.M3B.ConjA
public import LeanEval.Ore.Sporadic.M3B.StepTM

/-!
# M3B: `mfix (ρ aH0) = 4` (the form used by `StepTM`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

theorem mfix_eq_finrank_ker (A : GL (Fin 12) (ZMod 3)) :
    mfix A = finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))) := by
  unfold mfix fixS
  have : (Matrix.GeneralLinearGroup.toLin A : (Fin 12 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3)) - 1 =
      Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    rw [map_sub, Matrix.toLin'_one]; rfl
  rw [this]

theorem mfix_aH0 (hB : Bridge) : mfix (rhoH0 ⟨aH0, aH0_mem hB⟩) = 4 := by
  rw [mfix_eq_finrank_ker]
  have h : ((rhoH0 ⟨aH0, aH0_mem hB⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      CommData.actMat 3 tbq tbw tbM aH0 := coe_rhoL ⟨aH0, (aH0_mem hB).1⟩
  rw [h]; exact fixdim_aH0 hB

end CFSG.LeanEval.Ore.M3B
