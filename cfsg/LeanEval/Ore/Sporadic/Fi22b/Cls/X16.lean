module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO16D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO16_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO16_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_16 : classOK4X memK (xW.getD 16 []) 10 cgX16 gpX16 fxX16
    oAX16 oRX16 oGX16 oFX16 (xB.getD 16 0) = true := by
  decide +kernel

theorem covX_16 : ∀ i < 6, covOK (oRX16.getD i []).length 0 (oslX16 i) = true := by
  decide +kernel

theorem hsX_16 : ∀ i < 6, ∀ s ∈ oslX16 i, repsPart (cfg (gpX16.map fun c => (c, c)) (FXof2 (fxX16.map fun t => ((t.1, t.1), t.2, t.2))) cgX16 cgX16) oAX16 oRX16 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_16_0
  · simp only [oslX16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_16_1
  · simp only [oslX16, List.not_mem_nil] at hs
  · simp only [oslX16, List.not_mem_nil] at hs
  · simp only [oslX16, List.not_mem_nil] at hs
  · simp only [oslX16, List.not_mem_nil] at hs

theorem centX_16 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 16 []) = repXP (xW.getD 16 []) * h.1} ≤ xB.getD 16 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_16 oslX16 covX_16 hsX_16

theorem repXC_16 : repXC (xW.getD 16 []) = cgX16 := repXC_of_classOK4X classOKX_16

end CFSG.LeanEval.Ore.Fi22S
