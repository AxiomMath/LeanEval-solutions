module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R7
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_R8
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E0_0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E0_1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E0_2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E0_3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E1_0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35_E1_1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_35 : classOK4 memK (clsWA.getD 35 []) (clsWB.getD 35 []) 3 cg35 gp35 fx35
    oA35 oR35 oG35 oF35 (clsCent.getD 35 0) = true := by
  decide +kernel

@[expose] def oes35_0 : List (ℕ × ℕ) := [(0, 170), (170, 162), (332, 204), (536, 31)]

theorem esub_35_0 : ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).sub (5 - 0) (0 + 1) [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TR (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 78)] [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TRI (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 78)] = 0 := by
  refine sub_succ_eq_zero _ 4 1 _ _ oes35_0 (by decide +kernel) ?_
  intro s hs
  simp only [oes35_0, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact esl_35_0_0
  · exact esl_35_0_1
  · exact esl_35_0_2
  · exact esl_35_0_3

@[expose] def oes35_1 : List (ℕ × ℕ) := [(0, 422), (422, 49)]

theorem esub_35_1 : ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).sub (5 - 0) (0 + 1) [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TR (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 7)] [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TRI (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 7)] = 0 := by
  refine sub_succ_eq_zero _ 4 1 _ _ oes35_1 (by decide +kernel) ?_
  intro s hs
  simp only [oes35_1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact esl_35_1_0
  · exact esl_35_1_1

theorem hE_35 : ∀ i < 6, ∀ r ∈ oE35.getD i [], (oA35.getD i []).contains r = false ∧
    ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).sub (5 - i) (i + 1)
      [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TR (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off i + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos i r)]
      [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TRI (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off i + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos i r)] = 0 := by
  intro i hi r hr
  interval_cases i
  · have hr' : r ∈ [78, 7] := by simpa [oE35] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨by decide +kernel, esub_35_0⟩
    · exact ⟨by decide +kernel, esub_35_1⟩
  · simp [oE35] at hr
  · simp [oE35] at hr
  · simp [oE35] at hr
  · simp [oE35] at hr
  · simp [oE35] at hr

theorem cov_35 : ∀ i < 6, covOK (oR35.getD i []).length 0 (osl35 i) = true := by
  decide +kernel

theorem hs_35 : ∀ i < 6, ∀ s ∈ osl35 i, repsPartE (cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35) oA35 oR35 oE35 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact rslice_35_0
    · exact rslice_35_1
    · exact rslice_35_2
    · exact rslice_35_3
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_35_4
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_35_5
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_35_6
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_35_7
  · simp only [osl35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_35_8

theorem cent_le_35 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 35 []) (clsWB.getD 35 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 35 0 :=
  cent_le_of_classOK4E (fun x h => memK_sound x h) classOK_35 osl35 cov_35 hs_35 hE_35

theorem repC_35 : repC (clsWA.getD 35 []) (clsWB.getD 35 []) = cg35 := repC_of_classOK4 classOK_35

end CFSG.LeanEval.Ore.Fi22S
