module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO27D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO27_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO27_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO27_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO27_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_27 : classOK4X memK (xW.getD 27 []) 6 cgX27 gpX27 fxX27
    oAX27 oRX27 oGX27 oFX27 (xB.getD 27 0) = true := by
  decide +kernel

theorem covX_27 : ∀ i < 6, covOK (oRX27.getD i []).length 0 (oslX27 i) = true := by
  decide +kernel

theorem hsX_27 : ∀ i < 6, ∀ s ∈ oslX27 i, repsPart (cfg (gpX27.map fun c => (c, c)) (FXof2 (fxX27.map fun t => ((t.1, t.1), t.2, t.2))) cgX27 cgX27) oAX27 oRX27 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_27_0
  · simp only [oslX27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_27_1
  · simp only [oslX27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_27_2
  · simp only [oslX27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_27_3
  · simp only [oslX27, List.not_mem_nil] at hs
  · simp only [oslX27, List.not_mem_nil] at hs

theorem centX_27 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 27 []) = repXP (xW.getD 27 []) * h.1} ≤ xB.getD 27 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_27 oslX27 covX_27 hsX_27

theorem repXC_27 : repXC (xW.getD 27 []) = cgX27 := repXC_of_classOK4X classOKX_27

end CFSG.LeanEval.Ore.Fi22S
