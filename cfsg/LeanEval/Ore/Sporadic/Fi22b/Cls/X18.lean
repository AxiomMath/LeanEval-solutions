module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO18D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO18_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO18_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO18_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_18 : classOK4X memK (xW.getD 18 []) 10 cgX18 gpX18 fxX18
    oAX18 oRX18 oGX18 oFX18 (xB.getD 18 0) = true := by
  decide +kernel

theorem covX_18 : ∀ i < 6, covOK (oRX18.getD i []).length 0 (oslX18 i) = true := by
  decide +kernel

theorem hsX_18 : ∀ i < 6, ∀ s ∈ oslX18 i, repsPart (cfg (gpX18.map fun c => (c, c)) (FXof2 (fxX18.map fun t => ((t.1, t.1), t.2, t.2))) cgX18 cgX18) oAX18 oRX18 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_18_0
  · simp only [oslX18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_18_1
  · simp only [oslX18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_18_2
  · simp only [oslX18, List.not_mem_nil] at hs
  · simp only [oslX18, List.not_mem_nil] at hs
  · simp only [oslX18, List.not_mem_nil] at hs

theorem centX_18 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 18 []) = repXP (xW.getD 18 []) * h.1} ≤ xB.getD 18 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_18 oslX18 covX_18 hsX_18

theorem repXC_18 : repXC (xW.getD 18 []) = cgX18 := repXC_of_classOK4X classOKX_18

end CFSG.LeanEval.Ore.Fi22S
