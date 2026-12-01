module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO4D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO4_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO4_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO4_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO4_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_4 : classOK4X memK (xW.getD 4 []) 6 cgX4 gpX4 fxX4
    oAX4 oRX4 oGX4 oFX4 (xB.getD 4 0) = true := by
  decide +kernel

theorem covX_4 : ∀ i < 6, covOK (oRX4.getD i []).length 0 (oslX4 i) = true := by
  decide +kernel

theorem hsX_4 : ∀ i < 6, ∀ s ∈ oslX4 i, repsPart (cfg (gpX4.map fun c => (c, c)) (FXof2 (fxX4.map fun t => ((t.1, t.1), t.2, t.2))) cgX4 cgX4) oAX4 oRX4 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_4_0
  · simp only [oslX4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_4_1
  · simp only [oslX4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_4_2
  · simp only [oslX4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_4_3
  · simp only [oslX4, List.not_mem_nil] at hs
  · simp only [oslX4, List.not_mem_nil] at hs

theorem centX_4 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 4 []) = repXP (xW.getD 4 []) * h.1} ≤ xB.getD 4 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_4 oslX4 covX_4 hsX_4

theorem repXC_4 : repXC (xW.getD 4 []) = cgX4 := repXC_of_classOK4X classOKX_4

end CFSG.LeanEval.Ore.Fi22S
