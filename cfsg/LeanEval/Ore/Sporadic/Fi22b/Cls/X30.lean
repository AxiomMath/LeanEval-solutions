module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO30D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO30_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO30_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_30 : classOK4X memK (xW.getD 30 []) 10 cgX30 gpX30 fxX30
    oAX30 oRX30 oGX30 oFX30 (xB.getD 30 0) = true := by
  decide +kernel

theorem covX_30 : ∀ i < 6, covOK (oRX30.getD i []).length 0 (oslX30 i) = true := by
  decide +kernel

theorem hsX_30 : ∀ i < 6, ∀ s ∈ oslX30 i, repsPart (cfg (gpX30.map fun c => (c, c)) (FXof2 (fxX30.map fun t => ((t.1, t.1), t.2, t.2))) cgX30 cgX30) oAX30 oRX30 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_30_0
  · simp only [oslX30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_30_1
  · simp only [oslX30, List.not_mem_nil] at hs
  · simp only [oslX30, List.not_mem_nil] at hs
  · simp only [oslX30, List.not_mem_nil] at hs
  · simp only [oslX30, List.not_mem_nil] at hs

theorem centX_30 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 30 []) = repXP (xW.getD 30 []) * h.1} ≤ xB.getD 30 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_30 oslX30 covX_30 hsX_30

theorem repXC_30 : repXC (xW.getD 30 []) = cgX30 := repXC_of_classOK4X classOKX_30

end CFSG.LeanEval.Ore.Fi22S
