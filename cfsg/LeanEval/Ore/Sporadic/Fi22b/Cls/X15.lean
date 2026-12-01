module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO15D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO15_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO15_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO15_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO15_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_15 : classOK4X memK (xW.getD 15 []) 6 cgX15 gpX15 fxX15
    oAX15 oRX15 oGX15 oFX15 (xB.getD 15 0) = true := by
  decide +kernel

theorem covX_15 : ∀ i < 6, covOK (oRX15.getD i []).length 0 (oslX15 i) = true := by
  decide +kernel

theorem hsX_15 : ∀ i < 6, ∀ s ∈ oslX15 i, repsPart (cfg (gpX15.map fun c => (c, c)) (FXof2 (fxX15.map fun t => ((t.1, t.1), t.2, t.2))) cgX15 cgX15) oAX15 oRX15 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_15_0
  · simp only [oslX15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_15_1
  · simp only [oslX15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_15_2
  · simp only [oslX15, List.not_mem_nil] at hs
  · simp only [oslX15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_15_3
  · simp only [oslX15, List.not_mem_nil] at hs

theorem centX_15 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 15 []) = repXP (xW.getD 15 []) * h.1} ≤ xB.getD 15 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_15 oslX15 covX_15 hsX_15

theorem repXC_15 : repXC (xW.getD 15 []) = cgX15 := repXC_of_classOK4X classOKX_15

end CFSG.LeanEval.Ore.Fi22S
