module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO51D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO51_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO51_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_51 : classOK4X memK (xW.getD 51 []) 12 cgX51 gpX51 fxX51
    oAX51 oRX51 oGX51 oFX51 (xB.getD 51 0) = true := by
  decide +kernel

theorem covX_51 : ∀ i < 6, covOK (oRX51.getD i []).length 0 (oslX51 i) = true := by
  decide +kernel

theorem hsX_51 : ∀ i < 6, ∀ s ∈ oslX51 i, repsPart (cfg (gpX51.map fun c => (c, c)) (FXof2 (fxX51.map fun t => ((t.1, t.1), t.2, t.2))) cgX51 cgX51) oAX51 oRX51 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX51, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_51_0
  · simp only [oslX51, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_51_1
  · simp only [oslX51, List.not_mem_nil] at hs
  · simp only [oslX51, List.not_mem_nil] at hs
  · simp only [oslX51, List.not_mem_nil] at hs
  · simp only [oslX51, List.not_mem_nil] at hs

theorem centX_51 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 51 []) = repXP (xW.getD 51 []) * h.1} ≤ xB.getD 51 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_51 oslX51 covX_51 hsX_51

theorem repXC_51 : repXC (xW.getD 51 []) = cgX51 := repXC_of_classOK4X classOKX_51

end CFSG.LeanEval.Ore.Fi22S
