module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_25 : classOK4X memK (xW.getD 25 []) 6 cgX25 gpX25 fxX25
    oAX25 oRX25 oGX25 oFX25 (xB.getD 25 0) = true := by
  decide +kernel

theorem covX_25 : ∀ i < 6, covOK (oRX25.getD i []).length 0 (oslX25 i) = true := by
  decide +kernel

theorem hsX_25 : ∀ i < 6, ∀ s ∈ oslX25 i, repsPart (cfg (gpX25.map fun c => (c, c)) (FXof2 (fxX25.map fun t => ((t.1, t.1), t.2, t.2))) cgX25 cgX25) oAX25 oRX25 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_25_0
  · simp only [oslX25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_25_1
  · simp only [oslX25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_25_2
  · simp only [oslX25, List.not_mem_nil] at hs
  · simp only [oslX25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_25_3
  · simp only [oslX25, List.not_mem_nil] at hs

theorem centX_25 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 25 []) = repXP (xW.getD 25 []) * h.1} ≤ xB.getD 25 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_25 oslX25 covX_25 hsX_25

theorem repXC_25 : repXC (xW.getD 25 []) = cgX25 := repXC_of_classOK4X classOKX_25

end CFSG.LeanEval.Ore.Fi22S
