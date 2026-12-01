module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO21D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO21_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_21 : classOK4X memK (xW.getD 21 []) 36 cgX21 gpX21 fxX21
    oAX21 oRX21 oGX21 oFX21 (xB.getD 21 0) = true := by
  decide +kernel

theorem covX_21 : ∀ i < 6, covOK (oRX21.getD i []).length 0 (oslX21 i) = true := by
  decide +kernel

theorem hsX_21 : ∀ i < 6, ∀ s ∈ oslX21 i, repsPart (cfg (gpX21.map fun c => (c, c)) (FXof2 (fxX21.map fun t => ((t.1, t.1), t.2, t.2))) cgX21 cgX21) oAX21 oRX21 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_21_0
  · simp only [oslX21, List.not_mem_nil] at hs
  · simp only [oslX21, List.not_mem_nil] at hs
  · simp only [oslX21, List.not_mem_nil] at hs
  · simp only [oslX21, List.not_mem_nil] at hs
  · simp only [oslX21, List.not_mem_nil] at hs

theorem centX_21 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 21 []) = repXP (xW.getD 21 []) * h.1} ≤ xB.getD 21 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_21 oslX21 covX_21 hsX_21

theorem repXC_21 : repXC (xW.getD 21 []) = cgX21 := repXC_of_classOK4X classOKX_21

end CFSG.LeanEval.Ore.Fi22S
