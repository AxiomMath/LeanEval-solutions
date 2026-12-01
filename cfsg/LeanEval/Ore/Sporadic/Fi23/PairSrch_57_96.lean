module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B32
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B33
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B34
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B35
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B36
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B37
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B38
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B39
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B40
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B41
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B42
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B43
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B44
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B45
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B46
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B47
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B48
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_B49

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_57_96 : ((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).length ≤ 31690 := by decide +kernel

theorem blocks_57_96 : ∀ b < 50, ∀ c, 64 * b ≤ c → c < 64 * (b + 1) → c < 3169 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro b hb
  interval_cases b
  · exact fun c h1 h2 _ => blk_57_96_0 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_1 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_2 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_3 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_4 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_5 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_6 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_7 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_8 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_9 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_10 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_11 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_12 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_13 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_14 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_15 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_16 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_17 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_18 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_19 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_20 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_21 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_22 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_23 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_24 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_25 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_26 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_27 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_28 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_29 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_30 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_31 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_32 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_33 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_34 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_35 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_36 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_37 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_38 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_39 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_40 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_41 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_42 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_43 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_44 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_45 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_46 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_47 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_48 c (by omega) (by omega)
  · exact fun c h1 h2 _ => blk_57_96_49 c (by omega) (by omega)

theorem pair_57_96 : PairAt ⟨57, by decide⟩ ⟨96, by decide⟩ := by
  refine pairAt_of_chunks _ _ 10 (by norm_num) fun c => ?_
  by_cases hc : c < 3169
  · exact blocks_57_96 (c / 64) (by omega) c (by omega) (by omega) hc
  · rw [chunk_nil _ _ _ (le_trans len_57_96 (Nat.mul_le_mul_left 10 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
