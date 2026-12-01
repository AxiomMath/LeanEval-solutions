module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO39D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO39_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_39 : classOK4X memK (xW.getD 39 []) 24 cgX39 gpX39 fxX39
    oAX39 oRX39 oGX39 oFX39 (xB.getD 39 0) = true := by
  decide +kernel

theorem covX_39 : ∀ i < 6, covOK (oRX39.getD i []).length 0 (oslX39 i) = true := by
  decide +kernel

theorem hsX_39 : ∀ i < 6, ∀ s ∈ oslX39 i, repsPart (cfg (gpX39.map fun c => (c, c)) (FXof2 (fxX39.map fun t => ((t.1, t.1), t.2, t.2))) cgX39 cgX39) oAX39 oRX39 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX39, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_39_0
  · simp only [oslX39, List.not_mem_nil] at hs
  · simp only [oslX39, List.not_mem_nil] at hs
  · simp only [oslX39, List.not_mem_nil] at hs
  · simp only [oslX39, List.not_mem_nil] at hs
  · simp only [oslX39, List.not_mem_nil] at hs

theorem centX_39 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 39 []) = repXP (xW.getD 39 []) * h.1} ≤ xB.getD 39 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_39 oslX39 covX_39 hsX_39

theorem repXC_39 : repXC (xW.getD 39 []) = cgX39 := repXC_of_classOK4X classOKX_39

end CFSG.LeanEval.Ore.Fi22S
