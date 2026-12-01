module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO41D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO41_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO41_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_41 : classOK4X memK (xW.getD 41 []) 12 cgX41 gpX41 fxX41
    oAX41 oRX41 oGX41 oFX41 (xB.getD 41 0) = true := by
  decide +kernel

theorem covX_41 : ∀ i < 6, covOK (oRX41.getD i []).length 0 (oslX41 i) = true := by
  decide +kernel

theorem hsX_41 : ∀ i < 6, ∀ s ∈ oslX41 i, repsPart (cfg (gpX41.map fun c => (c, c)) (FXof2 (fxX41.map fun t => ((t.1, t.1), t.2, t.2))) cgX41 cgX41) oAX41 oRX41 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_41_0
  · simp only [oslX41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_41_1
  · simp only [oslX41, List.not_mem_nil] at hs
  · simp only [oslX41, List.not_mem_nil] at hs
  · simp only [oslX41, List.not_mem_nil] at hs
  · simp only [oslX41, List.not_mem_nil] at hs

theorem centX_41 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 41 []) = repXP (xW.getD 41 []) * h.1} ≤ xB.getD 41 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_41 oslX41 covX_41 hsX_41

theorem repXC_41 : repXC (xW.getD 41 []) = cgX41 := repXC_of_classOK4X classOKX_41

end CFSG.LeanEval.Ore.Fi22S
