module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO40_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_40 : classOK4X memK (xW.getD 40 []) 4 cgX40 gpX40 fxX40
    oAX40 oRX40 oGX40 oFX40 (xB.getD 40 0) = true := by
  decide +kernel

theorem covX_40 : ∀ i < 6, covOK (oRX40.getD i []).length 0 (oslX40 i) = true := by
  decide +kernel

theorem hsX_40 : ∀ i < 6, ∀ s ∈ oslX40 i, repsPart (cfg (gpX40.map fun c => (c, c)) (FXof2 (fxX40.map fun t => ((t.1, t.1), t.2, t.2))) cgX40 cgX40) oAX40 oRX40 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_40_0
  · simp only [oslX40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_40_1
  · simp only [oslX40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_40_2
  · simp only [oslX40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_40_3
  · simp only [oslX40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_40_4
  · simp only [oslX40, List.not_mem_nil] at hs

theorem centX_40 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 40 []) = repXP (xW.getD 40 []) * h.1} ≤ xB.getD 40 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_40 oslX40 covX_40 hsX_40

theorem repXC_40 : repXC (xW.getD 40 []) = cgX40 := repXC_of_classOK4X classOKX_40

end CFSG.LeanEval.Ore.Fi22S
