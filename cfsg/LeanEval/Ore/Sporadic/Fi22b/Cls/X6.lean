module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO6D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO6_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO6_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_6 : classOK4X memK (xW.getD 6 []) 12 cgX6 gpX6 fxX6
    oAX6 oRX6 oGX6 oFX6 (xB.getD 6 0) = true := by
  decide +kernel

theorem covX_6 : ∀ i < 6, covOK (oRX6.getD i []).length 0 (oslX6 i) = true := by
  decide +kernel

theorem hsX_6 : ∀ i < 6, ∀ s ∈ oslX6 i, repsPart (cfg (gpX6.map fun c => (c, c)) (FXof2 (fxX6.map fun t => ((t.1, t.1), t.2, t.2))) cgX6 cgX6) oAX6 oRX6 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_6_0
  · simp only [oslX6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_6_1
  · simp only [oslX6, List.not_mem_nil] at hs
  · simp only [oslX6, List.not_mem_nil] at hs
  · simp only [oslX6, List.not_mem_nil] at hs
  · simp only [oslX6, List.not_mem_nil] at hs

theorem centX_6 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 6 []) = repXP (xW.getD 6 []) * h.1} ≤ xB.getD 6 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_6 oslX6 covX_6 hsX_6

theorem repXC_6 : repXC (xW.getD 6 []) = cgX6 := repXC_of_classOK4X classOKX_6

end CFSG.LeanEval.Ore.Fi22S
