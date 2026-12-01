module

public import LeanEval.Ore.Sporadic.Fi24Big.Pair.P94_95.Masks
public import LeanEval.Ore.Sporadic.Fi24Big.PairRedHeavy

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def P94_95_x0_18_28 : List PA := [(false, 0, 273292)]
@[expose] def P94_95_t1_18_28 : List PA := [(false, 1, 252188)]
@[expose] def P94_95_t2_18_28 : List PA := [(false, 2, 181641)]
@[expose] def P94_95_x2_18_28 : List PA := (P94_95_x0_18_28 ++ P94_95_t1_18_28) ++ P94_95_t2_18_28

theorem P94_95_h1_18_28 : P94_95_cfg.Ts 1 P94_95_x0_18_28 = [P94_95_t1_18_28] := by decide +kernel
theorem P94_95_h2_18_28 : P94_95_cfg.Ts 2 (P94_95_x0_18_28 ++ P94_95_t1_18_28) = [P94_95_t2_18_28] := by decide +kernel
theorem P94_95_hT_18_28 : ∀ t ∈ P94_95_cfg.Ts 3 P94_95_x2_18_28, ∃ k < 93312, t = [(false, 3, k)] :=
  hT3_of (cs := P94_95_cs2) (frc := P94_95_frc) rfl P94_95_x2_18_28 (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
