module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO35D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO35_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO35_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO35_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO35_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_35 : classOK4X memK (xW.getD 35 []) 8 cgX35 gpX35 fxX35
    oAX35 oRX35 oGX35 oFX35 (xB.getD 35 0) = true := by
  decide +kernel

theorem covX_35 : ∀ i < 6, covOK (oRX35.getD i []).length 0 (oslX35 i) = true := by
  decide +kernel

theorem hsX_35 : ∀ i < 6, ∀ s ∈ oslX35 i, repsPart (cfg (gpX35.map fun c => (c, c)) (FXof2 (fxX35.map fun t => ((t.1, t.1), t.2, t.2))) cgX35 cgX35) oAX35 oRX35 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_35_0
  · simp only [oslX35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_35_1
  · simp only [oslX35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_35_2
  · simp only [oslX35, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_35_3
  · simp only [oslX35, List.not_mem_nil] at hs
  · simp only [oslX35, List.not_mem_nil] at hs

theorem centX_35 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 35 []) = repXP (xW.getD 35 []) * h.1} ≤ xB.getD 35 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_35 oslX35 covX_35 hsX_35

theorem repXC_35 : repXC (xW.getD 35 []) = cgX35 := repXC_of_classOK4X classOKX_35

end CFSG.LeanEval.Ore.Fi22S
