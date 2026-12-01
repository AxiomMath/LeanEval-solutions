module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO34D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO34_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO34_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_34 : classOK4X memK (xW.getD 34 []) 12 cgX34 gpX34 fxX34
    oAX34 oRX34 oGX34 oFX34 (xB.getD 34 0) = true := by
  decide +kernel

theorem covX_34 : ∀ i < 6, covOK (oRX34.getD i []).length 0 (oslX34 i) = true := by
  decide +kernel

theorem hsX_34 : ∀ i < 6, ∀ s ∈ oslX34 i, repsPart (cfg (gpX34.map fun c => (c, c)) (FXof2 (fxX34.map fun t => ((t.1, t.1), t.2, t.2))) cgX34 cgX34) oAX34 oRX34 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_34_0
  · simp only [oslX34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_34_1
  · simp only [oslX34, List.not_mem_nil] at hs
  · simp only [oslX34, List.not_mem_nil] at hs
  · simp only [oslX34, List.not_mem_nil] at hs
  · simp only [oslX34, List.not_mem_nil] at hs

theorem centX_34 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 34 []) = repXP (xW.getD 34 []) * h.1} ≤ xB.getD 34 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_34 oslX34 covX_34 hsX_34

theorem repXC_34 : repXC (xW.getD 34 []) = cgX34 := repXC_of_classOK4X classOKX_34

end CFSG.LeanEval.Ore.Fi22S
