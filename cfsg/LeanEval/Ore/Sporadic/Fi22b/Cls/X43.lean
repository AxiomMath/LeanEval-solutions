module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO43D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO43_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO43_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO43_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO43_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_43 : classOK4X memK (xW.getD 43 []) 6 cgX43 gpX43 fxX43
    oAX43 oRX43 oGX43 oFX43 (xB.getD 43 0) = true := by
  decide +kernel

theorem covX_43 : ∀ i < 6, covOK (oRX43.getD i []).length 0 (oslX43 i) = true := by
  decide +kernel

theorem hsX_43 : ∀ i < 6, ∀ s ∈ oslX43 i, repsPart (cfg (gpX43.map fun c => (c, c)) (FXof2 (fxX43.map fun t => ((t.1, t.1), t.2, t.2))) cgX43 cgX43) oAX43 oRX43 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_43_0
  · simp only [oslX43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_43_1
  · simp only [oslX43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_43_2
  · simp only [oslX43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_43_3
  · simp only [oslX43, List.not_mem_nil] at hs
  · simp only [oslX43, List.not_mem_nil] at hs

theorem centX_43 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 43 []) = repXP (xW.getD 43 []) * h.1} ≤ xB.getD 43 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_43 oslX43 covX_43 hsX_43

theorem repXC_43 : repXC (xW.getD 43 []) = cgX43 := repXC_of_classOK4X classOKX_43

end CFSG.LeanEval.Ore.Fi22S
