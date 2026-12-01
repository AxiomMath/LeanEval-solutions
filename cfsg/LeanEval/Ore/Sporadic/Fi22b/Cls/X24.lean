module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO24D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO24_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_24 : classOK4X memK (xW.getD 24 []) 42 cgX24 gpX24 fxX24
    oAX24 oRX24 oGX24 oFX24 (xB.getD 24 0) = true := by
  decide +kernel

theorem covX_24 : ∀ i < 6, covOK (oRX24.getD i []).length 0 (oslX24 i) = true := by
  decide +kernel

theorem hsX_24 : ∀ i < 6, ∀ s ∈ oslX24 i, repsPart (cfg (gpX24.map fun c => (c, c)) (FXof2 (fxX24.map fun t => ((t.1, t.1), t.2, t.2))) cgX24 cgX24) oAX24 oRX24 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_24_0
  · simp only [oslX24, List.not_mem_nil] at hs
  · simp only [oslX24, List.not_mem_nil] at hs
  · simp only [oslX24, List.not_mem_nil] at hs
  · simp only [oslX24, List.not_mem_nil] at hs
  · simp only [oslX24, List.not_mem_nil] at hs

theorem centX_24 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 24 []) = repXP (xW.getD 24 []) * h.1} ≤ xB.getD 24 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_24 oslX24 covX_24 hsX_24

theorem repXC_24 : repXC (xW.getD 24 []) = cgX24 := repXC_of_classOK4X classOKX_24

end CFSG.LeanEval.Ore.Fi22S
