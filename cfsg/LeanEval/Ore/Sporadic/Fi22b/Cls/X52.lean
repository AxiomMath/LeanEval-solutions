module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO52D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO52_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO52_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_52 : classOK4X memK (xW.getD 52 []) 16 cgX52 gpX52 fxX52
    oAX52 oRX52 oGX52 oFX52 (xB.getD 52 0) = true := by
  decide +kernel

theorem covX_52 : ∀ i < 6, covOK (oRX52.getD i []).length 0 (oslX52 i) = true := by
  decide +kernel

theorem hsX_52 : ∀ i < 6, ∀ s ∈ oslX52 i, repsPart (cfg (gpX52.map fun c => (c, c)) (FXof2 (fxX52.map fun t => ((t.1, t.1), t.2, t.2))) cgX52 cgX52) oAX52 oRX52 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_52_0
  · simp only [oslX52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_52_1
  · simp only [oslX52, List.not_mem_nil] at hs
  · simp only [oslX52, List.not_mem_nil] at hs
  · simp only [oslX52, List.not_mem_nil] at hs
  · simp only [oslX52, List.not_mem_nil] at hs

theorem centX_52 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 52 []) = repXP (xW.getD 52 []) * h.1} ≤ xB.getD 52 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_52 oslX52 covX_52 hsX_52

theorem repXC_52 : repXC (xW.getD 52 []) = cgX52 := repXC_of_classOK4X classOKX_52

end CFSG.LeanEval.Ore.Fi22S
