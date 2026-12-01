module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO50D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO50_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO50_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_50 : classOK4X memK (xW.getD 50 []) 12 cgX50 gpX50 fxX50
    oAX50 oRX50 oGX50 oFX50 (xB.getD 50 0) = true := by
  decide +kernel

theorem covX_50 : ∀ i < 6, covOK (oRX50.getD i []).length 0 (oslX50 i) = true := by
  decide +kernel

theorem hsX_50 : ∀ i < 6, ∀ s ∈ oslX50 i, repsPart (cfg (gpX50.map fun c => (c, c)) (FXof2 (fxX50.map fun t => ((t.1, t.1), t.2, t.2))) cgX50 cgX50) oAX50 oRX50 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_50_0
  · simp only [oslX50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_50_1
  · simp only [oslX50, List.not_mem_nil] at hs
  · simp only [oslX50, List.not_mem_nil] at hs
  · simp only [oslX50, List.not_mem_nil] at hs
  · simp only [oslX50, List.not_mem_nil] at hs

theorem centX_50 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 50 []) = repXP (xW.getD 50 []) * h.1} ≤ xB.getD 50 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_50 oslX50 covX_50 hsX_50

theorem repXC_50 : repXC (xW.getD 50 []) = cgX50 := repXC_of_classOK4X classOKX_50

end CFSG.LeanEval.Ore.Fi22S
