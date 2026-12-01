module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO46D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO46_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO46_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_46 : classOK4X memK (xW.getD 46 []) 12 cgX46 gpX46 fxX46
    oAX46 oRX46 oGX46 oFX46 (xB.getD 46 0) = true := by
  decide +kernel

theorem covX_46 : ∀ i < 6, covOK (oRX46.getD i []).length 0 (oslX46 i) = true := by
  decide +kernel

theorem hsX_46 : ∀ i < 6, ∀ s ∈ oslX46 i, repsPart (cfg (gpX46.map fun c => (c, c)) (FXof2 (fxX46.map fun t => ((t.1, t.1), t.2, t.2))) cgX46 cgX46) oAX46 oRX46 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX46, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_46_0
  · simp only [oslX46, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_46_1
  · simp only [oslX46, List.not_mem_nil] at hs
  · simp only [oslX46, List.not_mem_nil] at hs
  · simp only [oslX46, List.not_mem_nil] at hs
  · simp only [oslX46, List.not_mem_nil] at hs

theorem centX_46 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 46 []) = repXP (xW.getD 46 []) * h.1} ≤ xB.getD 46 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_46 oslX46 covX_46 hsX_46

theorem repXC_46 : repXC (xW.getD 46 []) = cgX46 := repXC_of_classOK4X classOKX_46

end CFSG.LeanEval.Ore.Fi22S
