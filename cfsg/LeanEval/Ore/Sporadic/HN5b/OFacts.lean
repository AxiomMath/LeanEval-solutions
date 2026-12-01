module

public import LeanEval.Ore.Sporadic.HN5b.OSound2
public import LeanEval.Ore.Sporadic.HN5b.OTsel
public import LeanEval.Ore.Sporadic.HN5b.OChk
public import LeanEval.Ore.Sporadic.HN5b.OChkA0
public import LeanEval.Ore.Sporadic.HN5b.OChkA1
public import LeanEval.Ore.Sporadic.HN5b.OChkA2
public import LeanEval.Ore.Sporadic.HN5b.OChkB0
public import LeanEval.Ore.Sporadic.HN5b.OChkB1
public import LeanEval.Ore.Sporadic.HN5b.OChkB2
public import LeanEval.Ore.Sporadic.HN5b.OChkV
public import LeanEval.Ore.Sporadic.HN5b.OChkN
public import LeanEval.Ore.Sporadic.FixKit.Sound
import Mathlib.Tactic.IntervalCases

/-! Statements extracted from the kernel checks on the orbit `Ω₂` (n = 1539000 lanes, 2^21 lane slots). -/

public section

namespace Om

open CFSG.KC CFSG.KC.YModel.Sch CFSG.KC.Benes

theorem rowA_chunk : ∀ c, c < 27 →
    allR (5 * c) (fun j => rowOK 2097152 21 NA0 (fun j i => ent Om.mats 0 j i) KcF 133 j) (min 5 (133 - 5 * c)) = true := by
  intro c hc
  interval_cases c
  · exact rowA_0
  · exact rowA_1
  · exact rowA_2
  · exact rowA_3
  · exact rowA_4
  · exact rowA_5
  · exact rowA_6
  · exact rowA_7
  · exact rowA_8
  · exact rowA_9
  · exact rowA_10
  · exact rowA_11
  · exact rowA_12
  · exact rowA_13
  · exact rowA_14
  · exact rowA_15
  · exact rowA_16
  · exact rowA_17
  · exact rowA_18
  · exact rowA_19
  · exact rowA_20
  · exact rowA_21
  · exact rowA_22
  · exact rowA_23
  · exact rowA_24
  · exact rowA_25
  · exact rowA_26

theorem rowA_all : ∀ j, j < 133 →
    rowOK 2097152 21 NA0 (fun j i => ent Om.mats 0 j i) KcF 133 j = true := by
  intro j hj
  have h := allR_true (rowA_chunk (j / 5) (by omega)) (j % 5) (by omega)
  rwa [show 5 * (j / 5) + j % 5 = j by omega] at h

theorem rowB_chunk : ∀ c, c < 27 →
    allR (5 * c) (fun j => rowOK 2097152 21 NB0 (fun j i => ent Om.mats 1 j i) KcF 133 j) (min 5 (133 - 5 * c)) = true := by
  intro c hc
  interval_cases c
  · exact rowB_0
  · exact rowB_1
  · exact rowB_2
  · exact rowB_3
  · exact rowB_4
  · exact rowB_5
  · exact rowB_6
  · exact rowB_7
  · exact rowB_8
  · exact rowB_9
  · exact rowB_10
  · exact rowB_11
  · exact rowB_12
  · exact rowB_13
  · exact rowB_14
  · exact rowB_15
  · exact rowB_16
  · exact rowB_17
  · exact rowB_18
  · exact rowB_19
  · exact rowB_20
  · exact rowB_21
  · exact rowB_22
  · exact rowB_23
  · exact rowB_24
  · exact rowB_25
  · exact rowB_26

theorem rowB_all : ∀ j, j < 133 →
    rowOK 2097152 21 NB0 (fun j i => ent Om.mats 1 j i) KcF 133 j = true := by
  intro j hj
  have h := allR_true (rowB_chunk (j / 5) (by omega)) (j % 5) (by omega)
  rwa [show 5 * (j / 5) + j % 5 = j by omega] at h

end Om
