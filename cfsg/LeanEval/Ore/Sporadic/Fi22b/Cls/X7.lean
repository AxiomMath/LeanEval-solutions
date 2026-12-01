module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO7_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_7 : classOK4X memK (xW.getD 7 []) 4 cgX7 gpX7 fxX7
    oAX7 oRX7 oGX7 oFX7 (xB.getD 7 0) = true := by
  decide +kernel

theorem covX_7 : ∀ i < 6, covOK (oRX7.getD i []).length 0 (oslX7 i) = true := by
  decide +kernel

theorem hsX_7 : ∀ i < 6, ∀ s ∈ oslX7 i, repsPart (cfg (gpX7.map fun c => (c, c)) (FXof2 (fxX7.map fun t => ((t.1, t.1), t.2, t.2))) cgX7 cgX7) oAX7 oRX7 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_0
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_1
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_2
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_3
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_4
  · simp only [oslX7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_7_5

theorem centX_7 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 7 []) = repXP (xW.getD 7 []) * h.1} ≤ xB.getD 7 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_7 oslX7 covX_7 hsX_7

theorem repXC_7 : repXC (xW.getD 7 []) = cgX7 := repXC_of_classOK4X classOKX_7

end CFSG.LeanEval.Ore.Fi22S
