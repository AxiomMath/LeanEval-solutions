module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_R7
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_7
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_8
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_9
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_10
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_11
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_12
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_13
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_14
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_15
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_16
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_17
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_18
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_19
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_20
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_21
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_22
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_23
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_24
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_25
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_26
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_27
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_28
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_29
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_30
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_31
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_32
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_33
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_34
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13_E0_35

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_13 : classOK4 memK (clsWA.getD 13 []) (clsWB.getD 13 []) 3 cg13 gp13 fx13
    oA13 oR13 oG13 oF13 (clsCent.getD 13 0) = true := by
  decide +kernel

@[expose] def oes13_0 : List (ℕ × ℕ) := [(0, 55), (55, 32), (87, 35), (122, 53), (175, 105), (280, 59), (339, 18), (357, 73), (430, 47), (477, 31), (508, 30), (538, 70), (608, 20), (628, 30), (658, 83), (741, 16), (757, 71), (828, 105), (933, 80), (1013, 69), (1082, 84), (1166, 36), (1202, 30), (1232, 64), (1296, 24), (1320, 26), (1346, 12), (1358, 28), (1386, 31), (1417, 75), (1492, 37), (1529, 32), (1561, 89), (1650, 68), (1718, 100), (1818, 102)]

theorem esub_13_0 : ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).sub (5 - 0) (0 + 1) [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TR (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off 0 + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos 0 7)] [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TRI (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off 0 + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos 0 7)] = 0 := by
  refine sub_succ_eq_zero _ 4 1 _ _ oes13_0 (by decide +kernel) ?_
  intro s hs
  simp only [oes13_0, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact esl_13_0_0
  · exact esl_13_0_1
  · exact esl_13_0_2
  · exact esl_13_0_3
  · exact esl_13_0_4
  · exact esl_13_0_5
  · exact esl_13_0_6
  · exact esl_13_0_7
  · exact esl_13_0_8
  · exact esl_13_0_9
  · exact esl_13_0_10
  · exact esl_13_0_11
  · exact esl_13_0_12
  · exact esl_13_0_13
  · exact esl_13_0_14
  · exact esl_13_0_15
  · exact esl_13_0_16
  · exact esl_13_0_17
  · exact esl_13_0_18
  · exact esl_13_0_19
  · exact esl_13_0_20
  · exact esl_13_0_21
  · exact esl_13_0_22
  · exact esl_13_0_23
  · exact esl_13_0_24
  · exact esl_13_0_25
  · exact esl_13_0_26
  · exact esl_13_0_27
  · exact esl_13_0_28
  · exact esl_13_0_29
  · exact esl_13_0_30
  · exact esl_13_0_31
  · exact esl_13_0_32
  · exact esl_13_0_33
  · exact esl_13_0_34
  · exact esl_13_0_35

theorem hE_13 : ∀ i < 6, ∀ r ∈ oE13.getD i [], (oA13.getD i []).contains r = false ∧
    ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).sub (5 - i) (i + 1)
      [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TR (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off i + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos i r)]
      [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TRI (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off i + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos i r)] = 0 := by
  intro i hi r hr
  interval_cases i
  · have hr' : r ∈ [7] := by simpa [oE13] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl
    · exact ⟨by decide +kernel, esub_13_0⟩
  · simp [oE13] at hr
  · simp [oE13] at hr
  · simp [oE13] at hr
  · simp [oE13] at hr
  · simp [oE13] at hr

theorem cov_13 : ∀ i < 6, covOK (oR13.getD i []).length 0 (osl13 i) = true := by
  decide +kernel

theorem hs_13 : ∀ i < 6, ∀ s ∈ osl13 i, repsPartE (cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13) oA13 oR13 oE13 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact rslice_13_0
    · exact rslice_13_1
    · exact rslice_13_2
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_13_3
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_13_4
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_13_5
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_13_6
  · simp only [osl13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_13_7

theorem cent_le_13 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 13 []) (clsWB.getD 13 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 13 0 :=
  cent_le_of_classOK4E (fun x h => memK_sound x h) classOK_13 osl13 cov_13 hs_13 hE_13

theorem repC_13 : repC (clsWA.getD 13 []) (clsWB.getD 13 []) = cg13 := repC_of_classOK4 classOK_13

end CFSG.LeanEval.Ore.Fi22S
