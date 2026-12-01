module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyBase
public import LeanEval.Ore.Sporadic.M3B.FixDim
public import LeanEval.Ore.Sporadic.M3B.ConjMfix

/-!
# `pair_cover_data`, leaf H: `y1_props`

The rank-`4` involution `y1` lies in `ρ(H0)`, squares to `1` and has an `8`-dimensional fixed space.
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

/-! ### `y1_props` -/

theorem coe_y1 : ((y1 : GL12) : Mat) = Y1mat := by
  apply cMat_inj
  rw [cMat_y1, Y1mat_code]

theorem mfix_y1 : mfix y1 = 8 := by
  rw [mfix_eq_finrank_ker, coe_y1]
  refine finrank_ker_of (k := 8) (r := 4) (by norm_num) _ y1B y1C y1F y1G ?_ ?_ ?_ <;>
    decide +kernel

/-- (small data leaf) the fixed rank-`4` involution `y1 = Wg wY1`: in `ρ(H0)`, `y1² = 1`,
`mfix y1 = 8`. -/
theorem y1_props : y1 ∈ rhoH0.range ∧ y1 * y1 = 1 ∧ mfix y1 = 8 := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  refine ⟨?_, ?_, mfix_y1⟩
  · exact Wg_mem _ (hgens _ (by simp)) (hgens _ (by simp)) (hgens _ (by simp)) _
  · apply Units.ext
    apply cMat_inj
    rw [Units.val_mul, cMat_mul, cMat_y1, Units.val_one, cId_ok]
    exact cY1_sq

end CFSG.LeanEval.Ore.M
