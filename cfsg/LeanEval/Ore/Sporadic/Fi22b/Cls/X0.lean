module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO0D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO0_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO0_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_0 : classOK4X memK (xW.getD 0 []) 8 cgX0 gpX0 fxX0
    oAX0 oRX0 oGX0 oFX0 (xB.getD 0 0) = true := by
  decide +kernel

theorem covX_0 : ∀ i < 6, covOK (oRX0.getD i []).length 0 (oslX0 i) = true := by
  decide +kernel

theorem hsX_0 : ∀ i < 6, ∀ s ∈ oslX0 i, repsPart (cfg (gpX0.map fun c => (c, c)) (FXof2 (fxX0.map fun t => ((t.1, t.1), t.2, t.2))) cgX0 cgX0) oAX0 oRX0 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX0, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_0_0
  · simp only [oslX0, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_0_1
  · simp only [oslX0, List.not_mem_nil] at hs
  · simp only [oslX0, List.not_mem_nil] at hs
  · simp only [oslX0, List.not_mem_nil] at hs
  · simp only [oslX0, List.not_mem_nil] at hs

theorem centX_0 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 0 []) = repXP (xW.getD 0 []) * h.1} ≤ xB.getD 0 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_0 oslX0 covX_0 hsX_0

theorem repXC_0 : repXC (xW.getD 0 []) = cgX0 := repXC_of_classOK4X classOKX_0

end CFSG.LeanEval.Ore.Fi22S
