module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO37D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO37_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO37_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO37_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO37_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_37 : classOK4X memK (xW.getD 37 []) 6 cgX37 gpX37 fxX37
    oAX37 oRX37 oGX37 oFX37 (xB.getD 37 0) = true := by
  decide +kernel

theorem covX_37 : ∀ i < 6, covOK (oRX37.getD i []).length 0 (oslX37 i) = true := by
  decide +kernel

theorem hsX_37 : ∀ i < 6, ∀ s ∈ oslX37 i, repsPart (cfg (gpX37.map fun c => (c, c)) (FXof2 (fxX37.map fun t => ((t.1, t.1), t.2, t.2))) cgX37 cgX37) oAX37 oRX37 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_37_0
  · simp only [oslX37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_37_1
  · simp only [oslX37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_37_2
  · simp only [oslX37, List.not_mem_nil] at hs
  · simp only [oslX37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_37_3
  · simp only [oslX37, List.not_mem_nil] at hs

theorem centX_37 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 37 []) = repXP (xW.getD 37 []) * h.1} ≤ xB.getD 37 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_37 oslX37 covX_37 hsX_37

theorem repXC_37 : repXC (xW.getD 37 []) = cgX37 := repXC_of_classOK4X classOKX_37

end CFSG.LeanEval.Ore.Fi22S
