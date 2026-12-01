module

public import LeanEval.Ore.Sporadic.Fi23.KX.R19D
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_1
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_2
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_3
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_4
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_5
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_6
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_7
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_8
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_9
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_10
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_11
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_12
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_13
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_14
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_15
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_16
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_17
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_18
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_19
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_20
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_0_21
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_1_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_1_1
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_1_2
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_1
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_2
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_3
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_4
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_5
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_6
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_7
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_8
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_9
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_10
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_11
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_12
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_13
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_14
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_15
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_2_16
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_3_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_4_0
public import LeanEval.Ore.Sporadic.Fi23.KX.R19_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r19_hcls : ∀ i < 6, ∀ t ∈ r19cfg.Ts i r19cfg.E.idC, r19cfg.E.dg t i ∈ r19A i ∨ r19cfg.condK i r19cfg.E.idC t = false ∨ r19cfg.sub (6 - 1 - i) (i + 1) t = 0 := by
  intro i hi
  interval_cases i
  · refine r19cfg.hcls_of_chunks r19A 0 1500 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_0_0
    | 1 => exact r19_0_1
    | 2 => exact r19_0_2
    | 3 => exact r19_0_3
    | 4 => exact r19_0_4
    | 5 => exact r19_0_5
    | 6 => exact r19_0_6
    | 7 => exact r19_0_7
    | 8 => exact r19_0_8
    | 9 => exact r19_0_9
    | 10 => exact r19_0_10
    | 11 => exact r19_0_11
    | 12 => exact r19_0_12
    | 13 => exact r19_0_13
    | 14 => exact r19_0_14
    | 15 => exact r19_0_15
    | 16 => exact r19_0_16
    | 17 => exact r19_0_17
    | 18 => exact r19_0_18
    | 19 => exact r19_0_19
    | 20 => exact r19_0_20
    | 21 => exact r19_0_21
    | n + 22 =>
      have h : (r19cfg.Ts 0 r19cfg.E.idC).length ≤ 33000 := by decide +kernel
      have h2 : (r19cfg.Ts 0 r19cfg.E.idC).length ≤ 1500 * (n + 22) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  · refine r19cfg.hcls_of_chunks r19A 1 1500 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_1_0
    | 1 => exact r19_1_1
    | 2 => exact r19_1_2
    | n + 3 =>
      have h : (r19cfg.Ts 1 r19cfg.E.idC).length ≤ 4500 := by decide +kernel
      have h2 : (r19cfg.Ts 1 r19cfg.E.idC).length ≤ 1500 * (n + 3) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  · refine r19cfg.hcls_of_chunks r19A 2 1500 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_2_0
    | 1 => exact r19_2_1
    | 2 => exact r19_2_2
    | 3 => exact r19_2_3
    | 4 => exact r19_2_4
    | 5 => exact r19_2_5
    | 6 => exact r19_2_6
    | 7 => exact r19_2_7
    | 8 => exact r19_2_8
    | 9 => exact r19_2_9
    | 10 => exact r19_2_10
    | 11 => exact r19_2_11
    | 12 => exact r19_2_12
    | 13 => exact r19_2_13
    | 14 => exact r19_2_14
    | 15 => exact r19_2_15
    | 16 => exact r19_2_16
    | n + 17 =>
      have h : (r19cfg.Ts 2 r19cfg.E.idC).length ≤ 25500 := by decide +kernel
      have h2 : (r19cfg.Ts 2 r19cfg.E.idC).length ≤ 1500 * (n + 17) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  · refine r19cfg.hcls_of_chunks r19A 3 288 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_3_0
    | n + 1 =>
      have h : (r19cfg.Ts 3 r19cfg.E.idC).length ≤ 288 := by decide +kernel
      have h2 : (r19cfg.Ts 3 r19cfg.E.idC).length ≤ 288 * (n + 1) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  · refine r19cfg.hcls_of_chunks r19A 4 1260 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_4_0
    | n + 1 =>
      have h : (r19cfg.Ts 4 r19cfg.E.idC).length ≤ 1260 := by decide +kernel
      have h2 : (r19cfg.Ts 4 r19cfg.E.idC).length ≤ 1260 * (n + 1) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl
  · refine r19cfg.hcls_of_chunks r19A 5 4 (by norm_num) ?_
    intro j
    match j with
    | 0 => exact r19_5_0
    | n + 1 =>
      have h : (r19cfg.Ts 5 r19cfg.E.idC).length ≤ 4 := by decide +kernel
      have h2 : (r19cfg.Ts 5 r19cfg.E.idC).length ≤ 4 * (n + 1) := by omega
      rw [chunk_nil _ _ _ h2]
      rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
