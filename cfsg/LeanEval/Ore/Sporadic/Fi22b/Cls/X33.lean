module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO33D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO33_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO33_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_33 : classOK4X memK (xW.getD 33 []) 18 cgX33 gpX33 fxX33
    oAX33 oRX33 oGX33 oFX33 (xB.getD 33 0) = true := by
  decide +kernel

theorem covX_33 : ∀ i < 6, covOK (oRX33.getD i []).length 0 (oslX33 i) = true := by
  decide +kernel

theorem hsX_33 : ∀ i < 6, ∀ s ∈ oslX33 i, repsPart (cfg (gpX33.map fun c => (c, c)) (FXof2 (fxX33.map fun t => ((t.1, t.1), t.2, t.2))) cgX33 cgX33) oAX33 oRX33 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX33, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_33_0
  · simp only [oslX33, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_33_1
  · simp only [oslX33, List.not_mem_nil] at hs
  · simp only [oslX33, List.not_mem_nil] at hs
  · simp only [oslX33, List.not_mem_nil] at hs
  · simp only [oslX33, List.not_mem_nil] at hs

theorem centX_33 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 33 []) = repXP (xW.getD 33 []) * h.1} ≤ xB.getD 33 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_33 oslX33 covX_33 hsX_33

theorem repXC_33 : repXC (xW.getD 33 []) = cgX33 := repXC_of_classOK4X classOKX_33

end CFSG.LeanEval.Ore.Fi22S
