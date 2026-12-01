module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO31D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO31_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO31_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO31_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO31_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_31 : classOK4X memK (xW.getD 31 []) 6 cgX31 gpX31 fxX31
    oAX31 oRX31 oGX31 oFX31 (xB.getD 31 0) = true := by
  decide +kernel

theorem covX_31 : ∀ i < 6, covOK (oRX31.getD i []).length 0 (oslX31 i) = true := by
  decide +kernel

theorem hsX_31 : ∀ i < 6, ∀ s ∈ oslX31 i, repsPart (cfg (gpX31.map fun c => (c, c)) (FXof2 (fxX31.map fun t => ((t.1, t.1), t.2, t.2))) cgX31 cgX31) oAX31 oRX31 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_31_0
  · simp only [oslX31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_31_1
  · simp only [oslX31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_31_2
  · simp only [oslX31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_31_3
  · simp only [oslX31, List.not_mem_nil] at hs
  · simp only [oslX31, List.not_mem_nil] at hs

theorem centX_31 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 31 []) = repXP (xW.getD 31 []) * h.1} ≤ xB.getD 31 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_31 oslX31 covX_31 hsX_31

theorem repXC_31 : repXC (xW.getD 31 []) = cgX31 := repXC_of_classOK4X classOKX_31

end CFSG.LeanEval.Ore.Fi22S
