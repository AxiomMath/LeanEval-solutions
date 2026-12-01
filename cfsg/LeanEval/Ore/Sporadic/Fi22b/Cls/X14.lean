module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO14D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO14_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO14_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_14 : classOK4X memK (xW.getD 14 []) 24 cgX14 gpX14 fxX14
    oAX14 oRX14 oGX14 oFX14 (xB.getD 14 0) = true := by
  decide +kernel

theorem covX_14 : ∀ i < 6, covOK (oRX14.getD i []).length 0 (oslX14 i) = true := by
  decide +kernel

theorem hsX_14 : ∀ i < 6, ∀ s ∈ oslX14 i, repsPart (cfg (gpX14.map fun c => (c, c)) (FXof2 (fxX14.map fun t => ((t.1, t.1), t.2, t.2))) cgX14 cgX14) oAX14 oRX14 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_14_0
  · simp only [oslX14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_14_1
  · simp only [oslX14, List.not_mem_nil] at hs
  · simp only [oslX14, List.not_mem_nil] at hs
  · simp only [oslX14, List.not_mem_nil] at hs
  · simp only [oslX14, List.not_mem_nil] at hs

theorem centX_14 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 14 []) = repXP (xW.getD 14 []) * h.1} ≤ xB.getD 14 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_14 oslX14 covX_14 hsX_14

theorem repXC_14 : repXC (xW.getD 14 []) = cgX14 := repXC_of_classOK4X classOKX_14

end CFSG.LeanEval.Ore.Fi22S
