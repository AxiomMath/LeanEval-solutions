module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO20D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO20_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO20_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO20_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_20 : classOK4X memK (xW.getD 20 []) 12 cgX20 gpX20 fxX20
    oAX20 oRX20 oGX20 oFX20 (xB.getD 20 0) = true := by
  decide +kernel

theorem covX_20 : ∀ i < 6, covOK (oRX20.getD i []).length 0 (oslX20 i) = true := by
  decide +kernel

theorem hsX_20 : ∀ i < 6, ∀ s ∈ oslX20 i, repsPart (cfg (gpX20.map fun c => (c, c)) (FXof2 (fxX20.map fun t => ((t.1, t.1), t.2, t.2))) cgX20 cgX20) oAX20 oRX20 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX20, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_20_0
  · simp only [oslX20, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_20_1
  · simp only [oslX20, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_20_2
  · simp only [oslX20, List.not_mem_nil] at hs
  · simp only [oslX20, List.not_mem_nil] at hs
  · simp only [oslX20, List.not_mem_nil] at hs

theorem centX_20 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 20 []) = repXP (xW.getD 20 []) * h.1} ≤ xB.getD 20 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_20 oslX20 covX_20 hsX_20

theorem repXC_20 : repXC (xW.getD 20 []) = cgX20 := repXC_of_classOK4X classOKX_20

end CFSG.LeanEval.Ore.Fi22S
