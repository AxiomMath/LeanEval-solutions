module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B32
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B33
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B34
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B35
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B36
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B37
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B38
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B39
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B40
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B41
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B42
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B43
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B44
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B45
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B46
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B47
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B48
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_B49

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_35_93 : ((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).length ≤ 31690 := by decide +kernel

theorem blocks_35_93 : ∀ b < 50, ∀ c, 64 * b ≤ c → c < 64 * (b + 1) → c < 3169 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro b hb
  interval_cases b
  · exact fun c h1 h2 _ => blk_35_93_0 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_1 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_2 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_3 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_4 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_5 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_6 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_7 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_8 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_9 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_10 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_11 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_12 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_13 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_14 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_15 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_16 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_17 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_18 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_19 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_20 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_21 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_22 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_23 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_24 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_25 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_26 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_27 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_28 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_29 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_30 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_31 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_32 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_33 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_34 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_35 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_36 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_37 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_38 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_39 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_40 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_41 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_42 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_43 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_44 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_45 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_46 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_47 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_48 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_35_93_49 c (by omega) (by omega)

theorem pair_35_93 : PairAt ⟨35, by decide⟩ ⟨93, by decide⟩ := by
  refine pairAt_of_chunks _ _ 10 (by norm_num) fun c => ?_
  by_cases hc : c < 3169
  · exact blocks_35_93 (c / 64) (by omega) c (by omega) (by omega) hc
  · rw [chunk_nil _ _ _ (le_trans len_35_93 (Nat.mul_le_mul_left 10 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
