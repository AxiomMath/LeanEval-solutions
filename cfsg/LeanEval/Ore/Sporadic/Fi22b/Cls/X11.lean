module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_11 : classOK4X memK (xW.getD 11 []) 4 cgX11 gpX11 fxX11
    oAX11 oRX11 oGX11 oFX11 (xB.getD 11 0) = true := by
  decide +kernel

theorem covX_11 : ∀ i < 6, covOK (oRX11.getD i []).length 0 (oslX11 i) = true := by
  decide +kernel

theorem hsX_11 : ∀ i < 6, ∀ s ∈ oslX11 i, repsPart (cfg (gpX11.map fun c => (c, c)) (FXof2 (fxX11.map fun t => ((t.1, t.1), t.2, t.2))) cgX11 cgX11) oAX11 oRX11 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_11_0
  · simp only [oslX11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_11_1
  · simp only [oslX11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_11_2
  · simp only [oslX11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_11_3
  · simp only [oslX11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_11_4
  · simp only [oslX11, List.not_mem_nil] at hs

theorem centX_11 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 11 []) = repXP (xW.getD 11 []) * h.1} ≤ xB.getD 11 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_11 oslX11 covX_11 hsX_11

theorem repXC_11 : repXC (xW.getD 11 []) = cgX11 := repXC_of_classOK4X classOKX_11

end CFSG.LeanEval.Ore.Fi22S
