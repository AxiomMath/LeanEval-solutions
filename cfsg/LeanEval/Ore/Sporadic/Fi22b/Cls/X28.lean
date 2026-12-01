module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO28D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO28_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO28_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_28 : classOK4X memK (xW.getD 28 []) 14 cgX28 gpX28 fxX28
    oAX28 oRX28 oGX28 oFX28 (xB.getD 28 0) = true := by
  decide +kernel

theorem covX_28 : ∀ i < 6, covOK (oRX28.getD i []).length 0 (oslX28 i) = true := by
  decide +kernel

theorem hsX_28 : ∀ i < 6, ∀ s ∈ oslX28 i, repsPart (cfg (gpX28.map fun c => (c, c)) (FXof2 (fxX28.map fun t => ((t.1, t.1), t.2, t.2))) cgX28 cgX28) oAX28 oRX28 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX28, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_28_0
  · simp only [oslX28, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_28_1
  · simp only [oslX28, List.not_mem_nil] at hs
  · simp only [oslX28, List.not_mem_nil] at hs
  · simp only [oslX28, List.not_mem_nil] at hs
  · simp only [oslX28, List.not_mem_nil] at hs

theorem centX_28 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 28 []) = repXP (xW.getD 28 []) * h.1} ≤ xB.getD 28 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_28 oslX28 covX_28 hsX_28

theorem repXC_28 : repXC (xW.getD 28 []) = cgX28 := repXC_of_classOK4X classOKX_28

end CFSG.LeanEval.Ore.Fi22S
