module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO42D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO42_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO42_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_42 : classOK4X memK (xW.getD 42 []) 12 cgX42 gpX42 fxX42
    oAX42 oRX42 oGX42 oFX42 (xB.getD 42 0) = true := by
  decide +kernel

theorem covX_42 : ∀ i < 6, covOK (oRX42.getD i []).length 0 (oslX42 i) = true := by
  decide +kernel

theorem hsX_42 : ∀ i < 6, ∀ s ∈ oslX42 i, repsPart (cfg (gpX42.map fun c => (c, c)) (FXof2 (fxX42.map fun t => ((t.1, t.1), t.2, t.2))) cgX42 cgX42) oAX42 oRX42 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_42_0
  · simp only [oslX42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_42_1
  · simp only [oslX42, List.not_mem_nil] at hs
  · simp only [oslX42, List.not_mem_nil] at hs
  · simp only [oslX42, List.not_mem_nil] at hs
  · simp only [oslX42, List.not_mem_nil] at hs

theorem centX_42 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 42 []) = repXP (xW.getD 42 []) * h.1} ≤ xB.getD 42 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_42 oslX42 covX_42 hsX_42

theorem repXC_42 : repXC (xW.getD 42 []) = cgX42 := repXC_of_classOK4X classOKX_42

end CFSG.LeanEval.Ore.Fi22S
