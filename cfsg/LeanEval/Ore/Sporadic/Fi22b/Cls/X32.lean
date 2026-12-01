module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO32_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_32 : classOK4X memK (xW.getD 32 []) 4 cgX32 gpX32 fxX32
    oAX32 oRX32 oGX32 oFX32 (xB.getD 32 0) = true := by
  decide +kernel

theorem covX_32 : ∀ i < 6, covOK (oRX32.getD i []).length 0 (oslX32 i) = true := by
  decide +kernel

theorem hsX_32 : ∀ i < 6, ∀ s ∈ oslX32 i, repsPart (cfg (gpX32.map fun c => (c, c)) (FXof2 (fxX32.map fun t => ((t.1, t.1), t.2, t.2))) cgX32 cgX32) oAX32 oRX32 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_0
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_1
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_2
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_3
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_4
  · simp only [oslX32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_32_5

theorem centX_32 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 32 []) = repXP (xW.getD 32 []) * h.1} ≤ xB.getD 32 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_32 oslX32 covX_32 hsX_32

theorem repXC_32 : repXC (xW.getD 32 []) = cgX32 := repXC_of_classOK4X classOKX_32

end CFSG.LeanEval.Ore.Fi22S
