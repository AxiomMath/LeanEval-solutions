module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO9D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO9_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO9_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO9_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_9 : classOK4X memK (xW.getD 9 []) 6 cgX9 gpX9 fxX9
    oAX9 oRX9 oGX9 oFX9 (xB.getD 9 0) = true := by
  decide +kernel

theorem covX_9 : ∀ i < 6, covOK (oRX9.getD i []).length 0 (oslX9 i) = true := by
  decide +kernel

theorem hsX_9 : ∀ i < 6, ∀ s ∈ oslX9 i, repsPart (cfg (gpX9.map fun c => (c, c)) (FXof2 (fxX9.map fun t => ((t.1, t.1), t.2, t.2))) cgX9 cgX9) oAX9 oRX9 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_9_0
  · simp only [oslX9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_9_1
  · simp only [oslX9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_9_2
  · simp only [oslX9, List.not_mem_nil] at hs
  · simp only [oslX9, List.not_mem_nil] at hs
  · simp only [oslX9, List.not_mem_nil] at hs

theorem centX_9 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 9 []) = repXP (xW.getD 9 []) * h.1} ≤ xB.getD 9 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_9 oslX9 covX_9 hsX_9

theorem repXC_9 : repXC (xW.getD 9 []) = cgX9 := repXC_of_classOK4X classOKX_9

end CFSG.LeanEval.Ore.Fi22S
