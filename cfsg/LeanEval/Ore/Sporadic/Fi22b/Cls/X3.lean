module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO3_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_3 : classOK4X memK (xW.getD 3 []) 2 cgX3 gpX3 fxX3
    oAX3 oRX3 oGX3 oFX3 (xB.getD 3 0) = true := by
  decide +kernel

theorem covX_3 : ∀ i < 6, covOK (oRX3.getD i []).length 0 (oslX3 i) = true := by
  decide +kernel

theorem hsX_3 : ∀ i < 6, ∀ s ∈ oslX3 i, repsPart (cfg (gpX3.map fun c => (c, c)) (FXof2 (fxX3.map fun t => ((t.1, t.1), t.2, t.2))) cgX3 cgX3) oAX3 oRX3 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_0
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_1
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_2
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_3
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_4
  · simp only [oslX3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_3_5

theorem centX_3 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 3 []) = repXP (xW.getD 3 []) * h.1} ≤ xB.getD 3 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_3 oslX3 covX_3 hsX_3

theorem repXC_3 : repXC (xW.getD 3 []) = cgX3 := repXC_of_classOK4X classOKX_3

end CFSG.LeanEval.Ore.Fi22S
