module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO19D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO19_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_19 : classOK4X memK (xW.getD 19 []) 30 cgX19 gpX19 fxX19
    oAX19 oRX19 oGX19 oFX19 (xB.getD 19 0) = true := by
  decide +kernel

theorem covX_19 : ∀ i < 6, covOK (oRX19.getD i []).length 0 (oslX19 i) = true := by
  decide +kernel

theorem hsX_19 : ∀ i < 6, ∀ s ∈ oslX19 i, repsPart (cfg (gpX19.map fun c => (c, c)) (FXof2 (fxX19.map fun t => ((t.1, t.1), t.2, t.2))) cgX19 cgX19) oAX19 oRX19 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX19, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_19_0
  · simp only [oslX19, List.not_mem_nil] at hs
  · simp only [oslX19, List.not_mem_nil] at hs
  · simp only [oslX19, List.not_mem_nil] at hs
  · simp only [oslX19, List.not_mem_nil] at hs
  · simp only [oslX19, List.not_mem_nil] at hs

theorem centX_19 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 19 []) = repXP (xW.getD 19 []) * h.1} ≤ xB.getD 19 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_19 oslX19 covX_19 hsX_19

theorem repXC_19 : repXC (xW.getD 19 []) = cgX19 := repXC_of_classOK4X classOKX_19

end CFSG.LeanEval.Ore.Fi22S
