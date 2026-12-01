module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyY
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyGrp
public import LeanEval.Ore.Sporadic.M3B.FixDim
public import LeanEval.Ore.Sporadic.M3B.ConjMfix
public import LeanEval.Ore.Sporadic.M3B.Syl.HcFinal2
public import LeanEval.Ore.Sporadic.BD.B3BP.HCardUImg

/-!
# `pair_cover_data`, leaf H: `H = C_{ρ(H0)}(y1)` and `|H| ≤ 2^14·3^4·5`
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg Wc mm cMat cId cMat_Wg cMat_mul cMat_inj cId_ok Wg_mem)

local notation "Mat" => Matrix (Fin 12) (Fin 12) (ZMod 3)
local notation "GL12" => GL (Fin 12) (ZMod 3)

/-! ### The centralizer `H` of `y1` and its Sylow `3`-subgroup `P3` -/

/-- `H = C_{ρ(H0)}(y1)` -/
noncomputable def Hy : Subgroup GL12 := Subgroup.centralizer ({y1} : Set GL12) ⊓ rhoH0.range

theorem mem_Hy {x : GL12} : x ∈ Hy ↔ y1 * x = x * y1 ∧ x ∈ rhoH0.range := by
  unfold Hy
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, eq_comm]

/-- `|H| ≤ 2^14·3^4·5`, by conjugation from `card_cent_rho_uH0_le`. -/
theorem card_Hy_le : Nat.card Hy ≤ 2 ^ 14 * 3 ^ 4 * 5 := by
  obtain ⟨hy1, hy1y, hy18⟩ := y1_props
  have hB := bridge_holds
  have ho : orderOf y1 = 2 := by
    refine orderOf_eq_prime (by rw [sq]; exact hy1y) ?_
    intro h1
    have := congrArg (fun u : GL12 => cMat (u : Mat)) h1
    simp only [cMat_y1, Units.val_one, cId_ok] at this
    exact cY1_ne this
  obtain ⟨h, hh, hyh⟩ := hcls8_of (rhoH0 ⟨uH0, uH0_mem hB⟩) (coe_rho_uH0 hB) y1 hy1 ho hy18
  exact le_trans (card_cent_le_of_eq_conj rhoH0.range hh hyh)
    (card_cent_rho_uH0_le ⟨uH0, uH0_mem hB⟩ rfl)

end CFSG.LeanEval.Ore.M
