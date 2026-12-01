module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO48D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO48_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_48 : classOK4X memK (xW.getD 48 []) 18 cgX48 gpX48 fxX48
    oAX48 oRX48 oGX48 oFX48 (xB.getD 48 0) = true := by
  decide +kernel

theorem covX_48 : ∀ i < 6, covOK (oRX48.getD i []).length 0 (oslX48 i) = true := by
  decide +kernel

theorem hsX_48 : ∀ i < 6, ∀ s ∈ oslX48 i, repsPart (cfg (gpX48.map fun c => (c, c)) (FXof2 (fxX48.map fun t => ((t.1, t.1), t.2, t.2))) cgX48 cgX48) oAX48 oRX48 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX48, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_48_0
  · simp only [oslX48, List.not_mem_nil] at hs
  · simp only [oslX48, List.not_mem_nil] at hs
  · simp only [oslX48, List.not_mem_nil] at hs
  · simp only [oslX48, List.not_mem_nil] at hs
  · simp only [oslX48, List.not_mem_nil] at hs

theorem centX_48 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 48 []) = repXP (xW.getD 48 []) * h.1} ≤ xB.getD 48 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_48 oslX48 covX_48 hsX_48

theorem repXC_48 : repXC (xW.getD 48 []) = cgX48 := repXC_of_classOK4X classOKX_48

end CFSG.LeanEval.Ore.Fi22S
