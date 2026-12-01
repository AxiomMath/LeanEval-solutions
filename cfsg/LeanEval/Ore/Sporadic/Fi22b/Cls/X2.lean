module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO2D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO2_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_2 : classOK4X memK (xW.getD 2 []) 24 cgX2 gpX2 fxX2
    oAX2 oRX2 oGX2 oFX2 (xB.getD 2 0) = true := by
  decide +kernel

theorem covX_2 : ∀ i < 6, covOK (oRX2.getD i []).length 0 (oslX2 i) = true := by
  decide +kernel

theorem hsX_2 : ∀ i < 6, ∀ s ∈ oslX2 i, repsPart (cfg (gpX2.map fun c => (c, c)) (FXof2 (fxX2.map fun t => ((t.1, t.1), t.2, t.2))) cgX2 cgX2) oAX2 oRX2 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_2_0
  · simp only [oslX2, List.not_mem_nil] at hs
  · simp only [oslX2, List.not_mem_nil] at hs
  · simp only [oslX2, List.not_mem_nil] at hs
  · simp only [oslX2, List.not_mem_nil] at hs
  · simp only [oslX2, List.not_mem_nil] at hs

theorem centX_2 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 2 []) = repXP (xW.getD 2 []) * h.1} ≤ xB.getD 2 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_2 oslX2 covX_2 hsX_2

theorem repXC_2 : repXC (xW.getD 2 []) = cgX2 := repXC_of_classOK4X classOKX_2

end CFSG.LeanEval.Ore.Fi22S
