module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_47 : classOK4X memK (xW.getD 47 []) 6 cgX47 gpX47 fxX47
    oAX47 oRX47 oGX47 oFX47 (xB.getD 47 0) = true := by
  decide +kernel

theorem covX_47 : ∀ i < 6, covOK (oRX47.getD i []).length 0 (oslX47 i) = true := by
  decide +kernel

theorem hsX_47 : ∀ i < 6, ∀ s ∈ oslX47 i, repsPart (cfg (gpX47.map fun c => (c, c)) (FXof2 (fxX47.map fun t => ((t.1, t.1), t.2, t.2))) cgX47 cgX47) oAX47 oRX47 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_47_0
  · simp only [oslX47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_47_1
  · simp only [oslX47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_47_2
  · simp only [oslX47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_47_3
  · simp only [oslX47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_47_4
  · simp only [oslX47, List.not_mem_nil] at hs

theorem centX_47 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 47 []) = repXP (xW.getD 47 []) * h.1} ≤ xB.getD 47 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_47 oslX47 covX_47 hsX_47

theorem repXC_47 : repXC (xW.getD 47 []) = cgX47 := repXC_of_classOK4X classOKX_47

end CFSG.LeanEval.Ore.Fi22S
