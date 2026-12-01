module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr2
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F0
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F1
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F2
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F3
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F4
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F5
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F6
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F7
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F8
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F9
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F10
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F11
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F12
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F13
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F14
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F15
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F16
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F17
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F18
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F19
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F20
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F21
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F22
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F23
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F24
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F25
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F26
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F27
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F28
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F29
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F30
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F31
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F32
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F33
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F34
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F35
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F36
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F37
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F38
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F39
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F40
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F41
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F42
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F43
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F44
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F45
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F46
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F47
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F48
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F49
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F50
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F51
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F52
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F53
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F54
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F55
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F56
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F57
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F58
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F59
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F60
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F61
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F62
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F63

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Block-wise check, in blocks of 500 points, that every fixed point of `c92` is in the list `F92`. -/
theorem fcAll : ∀ c, c < 64 → ((List.range 500).all fun i => !(Nat.blt (500*c + i) 31671) ||
    (!(Fi23Tab.fast.path.ev c92 (500*c + i) == 500*c + i) || F92.contains (500*c + i))) = true := by
  intro c hc
  interval_cases c
  · exact fc_0
  · exact fc_1
  · exact fc_2
  · exact fc_3
  · exact fc_4
  · exact fc_5
  · exact fc_6
  · exact fc_7
  · exact fc_8
  · exact fc_9
  · exact fc_10
  · exact fc_11
  · exact fc_12
  · exact fc_13
  · exact fc_14
  · exact fc_15
  · exact fc_16
  · exact fc_17
  · exact fc_18
  · exact fc_19
  · exact fc_20
  · exact fc_21
  · exact fc_22
  · exact fc_23
  · exact fc_24
  · exact fc_25
  · exact fc_26
  · exact fc_27
  · exact fc_28
  · exact fc_29
  · exact fc_30
  · exact fc_31
  · exact fc_32
  · exact fc_33
  · exact fc_34
  · exact fc_35
  · exact fc_36
  · exact fc_37
  · exact fc_38
  · exact fc_39
  · exact fc_40
  · exact fc_41
  · exact fc_42
  · exact fc_43
  · exact fc_44
  · exact fc_45
  · exact fc_46
  · exact fc_47
  · exact fc_48
  · exact fc_49
  · exact fc_50
  · exact fc_51
  · exact fc_52
  · exact fc_53
  · exact fc_54
  · exact fc_55
  · exact fc_56
  · exact fc_57
  · exact fc_58
  · exact fc_59
  · exact fc_60
  · exact fc_61
  · exact fc_62
  · exact fc_63

/-- Every fixed point of `c92` below `31671` lies in `F92`. -/
theorem hF92 : ∀ z < 31671, Fi23Tab.fast.path.ev c92 z = z → z ∈ F92 := by
  intro z hz hev
  have h := fcAll (z / 500) (by omega)
  rw [List.all_eq_true] at h
  have h2 := h (z % 500) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  have e : 500 * (z / 500) + z % 500 = z := Nat.div_add_mod z 500
  rw [e] at h2
  have hb : Nat.blt z 31671 = true := by rw [Nat.blt_eq]; exact hz
  rw [hb] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    List.contains_iff_mem] at h2
  rcases h2 with h2 | h2
  · exact absurd hev h2
  · exact h2

end CFSG.LeanEval.Ore.Fi23S.Asm
