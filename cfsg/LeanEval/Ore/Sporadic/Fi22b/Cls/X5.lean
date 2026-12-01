module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO5_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_5 : classOK4X memK (xW.getD 5 []) 4 cgX5 gpX5 fxX5
    oAX5 oRX5 oGX5 oFX5 (xB.getD 5 0) = true := by
  decide +kernel

theorem covX_5 : ∀ i < 6, covOK (oRX5.getD i []).length 0 (oslX5 i) = true := by
  decide +kernel

theorem hsX_5 : ∀ i < 6, ∀ s ∈ oslX5 i, repsPart (cfg (gpX5.map fun c => (c, c)) (FXof2 (fxX5.map fun t => ((t.1, t.1), t.2, t.2))) cgX5 cgX5) oAX5 oRX5 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_0
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_1
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_2
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_3
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_4
  · simp only [oslX5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_5_5

theorem centX_5 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 5 []) = repXP (xW.getD 5 []) * h.1} ≤ xB.getD 5 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_5 oslX5 covX_5 hsX_5

theorem repXC_5 : repXC (xW.getD 5 []) = cgX5 := repXC_of_classOK4X classOKX_5

end CFSG.LeanEval.Ore.Fi22S
