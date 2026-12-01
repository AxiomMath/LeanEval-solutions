module

public import LeanEval.Ore.Sporadic.Co2.Std.Data
public import LeanEval.Ore.Sporadic.Co2.Std.Lev0
public import LeanEval.Ore.Sporadic.Co2.Std.Lev1
public import LeanEval.Ore.Sporadic.Co2.Std.Lev2
public import LeanEval.Ore.Sporadic.Co2.Std.Lev3
public import LeanEval.Ore.Sporadic.Co2.Std.Lev4
public import LeanEval.Ore.Sporadic.Co2.Std.Lev5
public import LeanEval.Ore.Sporadic.Co2.Std.Lens

/-! # Certificate chunk for Conway group Co₂

One slice of the kernel-checked certificate used in the Ore argument for Conway group Co₂ (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `hlev`, `hprod`, `hbs`, `CF`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.Std

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem hlev : ∀ k < 6, levelOK DD cd0 k = true := by
  intro k hk
  interval_cases k
  exacts [lev0, lev1, lev2, lev3, lev4, lev5]

theorem hprod : ∏ k ∈ Finset.range 6, (cd0.Ts.getD k []).length = 42305421312000 := by
  rw [prod_range_map, lensOK]
  norm_num [lens]

theorem hbs : 6 ≤ cd0.bs.length := by decide

theorem CF : ChainFacts DD cd0.bs cd0.Ts 6 :=
  chainFacts_of_levelOK hBD cd0 6 hlev (by rw [card_JD, hprod])

end CFSG.LeanEval.Ore.Co2M.Std
