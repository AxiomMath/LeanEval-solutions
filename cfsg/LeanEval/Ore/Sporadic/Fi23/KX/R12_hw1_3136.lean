module

public import LeanEval.Ore.Sporadic.Fi23.KX.R12D
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_1
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_2
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_3
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_4
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_5
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_6
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_7
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_8
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_9
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_10
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_11
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_12
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_13
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_14
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_15
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_16
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_17
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_18
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_19
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_20
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_21
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_22
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_23
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_24
public import LeanEval.Ore.Sporadic.Fi23.KX.R12_h1_3136_25

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r12_hz1_3136 : r12cfg.sub (6 - 1 - 1) (1 + 1) [(false, 1, 3136)] = 0 := by
  have hz : r12cfg.sub (3 + 1) (2) [(false, 1, 3136)] = 0 := by
    refine r12cfg.sub_zero_of_chunks 3 2 [(false, 1, 3136)] 1000 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r12_h1_3136_0
    | 1 => exact r12_h1_3136_1
    | 2 => exact r12_h1_3136_2
    | 3 => exact r12_h1_3136_3
    | 4 => exact r12_h1_3136_4
    | 5 => exact r12_h1_3136_5
    | 6 => exact r12_h1_3136_6
    | 7 => exact r12_h1_3136_7
    | 8 => exact r12_h1_3136_8
    | 9 => exact r12_h1_3136_9
    | 10 => exact r12_h1_3136_10
    | 11 => exact r12_h1_3136_11
    | 12 => exact r12_h1_3136_12
    | 13 => exact r12_h1_3136_13
    | 14 => exact r12_h1_3136_14
    | 15 => exact r12_h1_3136_15
    | 16 => exact r12_h1_3136_16
    | 17 => exact r12_h1_3136_17
    | 18 => exact r12_h1_3136_18
    | 19 => exact r12_h1_3136_19
    | 20 => exact r12_h1_3136_20
    | 21 => exact r12_h1_3136_21
    | 22 => exact r12_h1_3136_22
    | 23 => exact r12_h1_3136_23
    | 24 => exact r12_h1_3136_24
    | 25 => exact r12_h1_3136_25
    | m + 26 =>
      have h1 : (r12cfg.Ts 2 [(false, 1, 3136)]).length ≤ 26000 := by decide +kernel
      have h2 : (r12cfg.Ts 2 [(false, 1, 3136)]).length ≤ 1000 * (m + 26) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  exact hz

theorem r12_hw1_3136 : (((r12cfg.Ts 1 r12cfg.E.idC).drop 3136).take 1).all (r12cfg.clsT r12A 1) = true := by
  have hw : ((r12cfg.Ts 1 r12cfg.E.idC).drop 3136).take 1 = [[(false, 1, 3136)]] := by decide +kernel
  rw [hw]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact Cfg.clsT_of_sub_zero _ _ _ _ r12_hz1_3136

end CFSG.LeanEval.Ore.Fi23S.Asm
