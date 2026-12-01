module

public import LeanEval.Ore.Sporadic.Co1.Cls.D072
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_0
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_1
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_2
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_3
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_4
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_5
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_6
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_7
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_8
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_9
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_10
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_11
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_12
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_13
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_14
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_15
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_16
public import LeanEval.Ore.Sporadic.Co1.Cls.L072_17
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.C072

open CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1 CFSG.KC.Co1B CFSG.KC.Co1F2
  CFSG.KC.M1F2

theorem lvl0 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 0 = true :=
  levelP_of_chunks (by quickRfl) ch0_0 ch0_1 ch0_2 ch0_3 (by quickRfl)

theorem lvl1 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 1 = true :=
  levelP_of_chunks (by quickRfl) ch1_0 ch1_1 ch1_2 ch1_3 (by quickRfl)

theorem lvl2 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 2 = true :=
  levelP_of_chunks (by quickRfl) ch2_0 ch2_1 ch2_2 ch2_3 (by quickRfl)

theorem lvl3 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 3 = true :=
  levelP_of_chunks (by quickRfl) ch3_0 ch3_1 ch3_2 ch3_3 (by quickRfl)

theorem lvl4 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 4 = true :=
  levelP_of_chunks (by quickRfl) ch4_0 ch4_1 ch4_2 ch4_3 (by quickRfl)

theorem lvl5 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 5 = true :=
  levelP_of_chunks (by quickRfl) ch5_0 ch5_1 ch5_2 ch5_3 (by quickRfl)

theorem lvl6 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 6 = true :=
  levelP_of_chunks (by quickRfl) ch6_0 ch6_1 ch6_2 ch6_3 (by quickRfl)

theorem lvl7 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 7 = true :=
  levelP_of_chunks (by quickRfl) ch7_0 ch7_1 ch7_2 ch7_3 (by quickRfl)

theorem lvl8 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 8 = true :=
  levelP_of_chunks (by quickRfl) ch8_0 ch8_1 ch8_2 ch8_3 (by quickRfl)

theorem lvl9 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 9 = true :=
  levelP_of_chunks (by quickRfl) ch9_0 ch9_1 ch9_2 ch9_3 (by quickRfl)

theorem lvl10 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 10 = true :=
  levelP_of_chunks (by quickRfl) ch10_0 ch10_1 ch10_2 ch10_3 (by quickRfl)

theorem lvl11 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 11 = true :=
  levelP_of_chunks (by quickRfl) ch11_0 ch11_1 ch11_2 ch11_3 (by quickRfl)

theorem lvl12 : levelP n (tlP r.pk n) T0 T1 T2 base conds cnts 12 = true :=
  levelP_of_chunks (by quickRfl) ch12_0 ch12_1 ch12_2 ch12_3 (by quickRfl)

theorem hl : ∀ i < base.length, levelP n (tlP r.pk n) T0 T1 T2 base conds cnts i = true := by
  intro i hi
  have h : i < 13 := by simpa [base] using hi
  interval_cases i
  exacts [lvl0, lvl1, lvl2, lvl3, lvl4, lvl5, lvl6, lvl7, lvl8, lvl9, lvl10, lvl11, lvl12]

theorem cert : ClassCert cd := by
  have hT' := hT
  simp only [Bool.and_eq_true, beq_iff_eq] at hT'
  have hs := class_sound (x := x) (y := y) (r := r) n hT'.1.1 hT'.1.2 hT'.2 (base := base) (conds := conds) (cnts := cnts)
    (span := span) (comb := comb) (Nat.eq_of_beq_eq_true wit) (by decide) (by decide) hl spn
  refine ⟨hs.1, hs.2.trans (by decide), ?_, ?_⟩
  · exact orderOf_of_pk r n pv (by decide) prm ordc
  · intro p hp
    have hp' : p ∈ sig := hp
    simp only [sig, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact sg0

end CFSG.LeanEval.Ore.Co1S.C072
