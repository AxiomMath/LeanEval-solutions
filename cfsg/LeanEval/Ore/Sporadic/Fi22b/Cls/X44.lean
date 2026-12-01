module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO44_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_44 : classOK4X memK (xW.getD 44 []) 6 cgX44 gpX44 fxX44
    oAX44 oRX44 oGX44 oFX44 (xB.getD 44 0) = true := by
  decide +kernel

theorem covX_44 : ∀ i < 6, covOK (oRX44.getD i []).length 0 (oslX44 i) = true := by
  decide +kernel

theorem hsX_44 : ∀ i < 6, ∀ s ∈ oslX44 i, repsPart (cfg (gpX44.map fun c => (c, c)) (FXof2 (fxX44.map fun t => ((t.1, t.1), t.2, t.2))) cgX44 cgX44) oAX44 oRX44 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX44, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_44_0
  · simp only [oslX44, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_44_1
  · simp only [oslX44, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_44_2
  · simp only [oslX44, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_44_3
  · simp only [oslX44, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_44_4
  · simp only [oslX44, List.not_mem_nil] at hs

theorem centX_44 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 44 []) = repXP (xW.getD 44 []) * h.1} ≤ xB.getD 44 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_44 oslX44 covX_44 hsX_44

theorem repXC_44 : repXC (xW.getD 44 []) = cgX44 := repXC_of_classOK4X classOKX_44

end CFSG.LeanEval.Ore.Fi22S
