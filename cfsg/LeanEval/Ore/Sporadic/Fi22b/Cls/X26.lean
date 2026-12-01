module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO26_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_26 : classOK4X memK (xW.getD 26 []) 2 cgX26 gpX26 fxX26
    oAX26 oRX26 oGX26 oFX26 (xB.getD 26 0) = true := by
  decide +kernel

theorem covX_26 : ∀ i < 6, covOK (oRX26.getD i []).length 0 (oslX26 i) = true := by
  decide +kernel

theorem hsX_26 : ∀ i < 6, ∀ s ∈ oslX26 i, repsPart (cfg (gpX26.map fun c => (c, c)) (FXof2 (fxX26.map fun t => ((t.1, t.1), t.2, t.2))) cgX26 cgX26) oAX26 oRX26 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_0
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_1
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_2
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_3
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_4
  · simp only [oslX26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_26_5

theorem centX_26 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 26 []) = repXP (xW.getD 26 []) * h.1} ≤ xB.getD 26 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_26 oslX26 covX_26 hsX_26

theorem repXC_26 : repXC (xW.getD 26 []) = cgX26 := repXC_of_classOK4X classOKX_26

end CFSG.LeanEval.Ore.Fi22S
