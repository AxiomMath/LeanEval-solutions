module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO23D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO23_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO23_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO23_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_23 : classOK4X memK (xW.getD 23 []) 14 cgX23 gpX23 fxX23
    oAX23 oRX23 oGX23 oFX23 (xB.getD 23 0) = true := by
  decide +kernel

theorem covX_23 : ∀ i < 6, covOK (oRX23.getD i []).length 0 (oslX23 i) = true := by
  decide +kernel

theorem hsX_23 : ∀ i < 6, ∀ s ∈ oslX23 i, repsPart (cfg (gpX23.map fun c => (c, c)) (FXof2 (fxX23.map fun t => ((t.1, t.1), t.2, t.2))) cgX23 cgX23) oAX23 oRX23 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_23_0
  · simp only [oslX23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_23_1
  · simp only [oslX23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_23_2
  · simp only [oslX23, List.not_mem_nil] at hs
  · simp only [oslX23, List.not_mem_nil] at hs
  · simp only [oslX23, List.not_mem_nil] at hs

theorem centX_23 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 23 []) = repXP (xW.getD 23 []) * h.1} ≤ xB.getD 23 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_23 oslX23 covX_23 hsX_23

theorem repXC_23 : repXC (xW.getD 23 []) = cgX23 := repXC_of_classOK4X classOKX_23

end CFSG.LeanEval.Ore.Fi22S
