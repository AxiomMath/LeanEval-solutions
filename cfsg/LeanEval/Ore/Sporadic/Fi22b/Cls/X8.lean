module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO8_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_8 : classOK4X memK (xW.getD 8 []) 2 cgX8 gpX8 fxX8
    oAX8 oRX8 oGX8 oFX8 (xB.getD 8 0) = true := by
  decide +kernel

theorem covX_8 : ∀ i < 6, covOK (oRX8.getD i []).length 0 (oslX8 i) = true := by
  decide +kernel

theorem hsX_8 : ∀ i < 6, ∀ s ∈ oslX8 i, repsPart (cfg (gpX8.map fun c => (c, c)) (FXof2 (fxX8.map fun t => ((t.1, t.1), t.2, t.2))) cgX8 cgX8) oAX8 oRX8 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_8_0
  · simp only [oslX8, List.not_mem_nil] at hs
  · simp only [oslX8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_8_1
  · simp only [oslX8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_8_2
  · simp only [oslX8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_8_3
  · simp only [oslX8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_8_4

theorem centX_8 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 8 []) = repXP (xW.getD 8 []) * h.1} ≤ xB.getD 8 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_8 oslX8 covX_8 hsX_8

theorem repXC_8 : repXC (xW.getD 8 []) = cgX8 := repXC_of_classOK4X classOKX_8

end CFSG.LeanEval.Ore.Fi22S
