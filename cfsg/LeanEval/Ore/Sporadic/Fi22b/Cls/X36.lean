module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO36D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO36_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO36_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO36_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO36_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_36 : classOK4X memK (xW.getD 36 []) 12 cgX36 gpX36 fxX36
    oAX36 oRX36 oGX36 oFX36 (xB.getD 36 0) = true := by
  decide +kernel

theorem covX_36 : ∀ i < 6, covOK (oRX36.getD i []).length 0 (oslX36 i) = true := by
  decide +kernel

theorem hsX_36 : ∀ i < 6, ∀ s ∈ oslX36 i, repsPart (cfg (gpX36.map fun c => (c, c)) (FXof2 (fxX36.map fun t => ((t.1, t.1), t.2, t.2))) cgX36 cgX36) oAX36 oRX36 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_36_0
  · simp only [oslX36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_36_1
  · simp only [oslX36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_36_2
  · simp only [oslX36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_36_3
  · simp only [oslX36, List.not_mem_nil] at hs
  · simp only [oslX36, List.not_mem_nil] at hs

theorem centX_36 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 36 []) = repXP (xW.getD 36 []) * h.1} ≤ xB.getD 36 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_36 oslX36 covX_36 hsX_36

theorem repXC_36 : repXC (xW.getD 36 []) = cgX36 := repXC_of_classOK4X classOKX_36

end CFSG.LeanEval.Ore.Fi22S
