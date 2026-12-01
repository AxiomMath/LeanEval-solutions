module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO22_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_22 : classOK4X memK (xW.getD 22 []) 6 cgX22 gpX22 fxX22
    oAX22 oRX22 oGX22 oFX22 (xB.getD 22 0) = true := by
  decide +kernel

theorem covX_22 : ∀ i < 6, covOK (oRX22.getD i []).length 0 (oslX22 i) = true := by
  decide +kernel

theorem hsX_22 : ∀ i < 6, ∀ s ∈ oslX22 i, repsPart (cfg (gpX22.map fun c => (c, c)) (FXof2 (fxX22.map fun t => ((t.1, t.1), t.2, t.2))) cgX22 cgX22) oAX22 oRX22 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_22_0
  · simp only [oslX22, List.not_mem_nil] at hs
  · simp only [oslX22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_22_1
  · simp only [oslX22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_22_2
  · simp only [oslX22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_22_3
  · simp only [oslX22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_22_4

theorem centX_22 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 22 []) = repXP (xW.getD 22 []) * h.1} ≤ xB.getD 22 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_22 oslX22 covX_22 hsX_22

theorem repXC_22 : repXC (xW.getD 22 []) = cgX22 := repXC_of_classOK4X classOKX_22

end CFSG.LeanEval.Ore.Fi22S
