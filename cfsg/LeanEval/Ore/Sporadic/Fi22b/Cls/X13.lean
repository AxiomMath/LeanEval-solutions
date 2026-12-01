module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO13D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO13_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO13_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO13_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO13_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_13 : classOK4X memK (xW.getD 13 []) 8 cgX13 gpX13 fxX13
    oAX13 oRX13 oGX13 oFX13 (xB.getD 13 0) = true := by
  decide +kernel

theorem covX_13 : ∀ i < 6, covOK (oRX13.getD i []).length 0 (oslX13 i) = true := by
  decide +kernel

theorem hsX_13 : ∀ i < 6, ∀ s ∈ oslX13 i, repsPart (cfg (gpX13.map fun c => (c, c)) (FXof2 (fxX13.map fun t => ((t.1, t.1), t.2, t.2))) cgX13 cgX13) oAX13 oRX13 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_13_0
  · simp only [oslX13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_13_1
  · simp only [oslX13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_13_2
  · simp only [oslX13, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_13_3
  · simp only [oslX13, List.not_mem_nil] at hs
  · simp only [oslX13, List.not_mem_nil] at hs

theorem centX_13 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 13 []) = repXP (xW.getD 13 []) * h.1} ≤ xB.getD 13 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_13 oslX13 covX_13 hsX_13

theorem repXC_13 : repXC (xW.getD 13 []) = cgX13 := repXC_of_classOK4X classOKX_13

end CFSG.LeanEval.Ore.Fi22S
