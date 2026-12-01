module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO45D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO45_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO45_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO45_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO45_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_45 : classOK4X memK (xW.getD 45 []) 12 cgX45 gpX45 fxX45
    oAX45 oRX45 oGX45 oFX45 (xB.getD 45 0) = true := by
  decide +kernel

theorem covX_45 : ∀ i < 6, covOK (oRX45.getD i []).length 0 (oslX45 i) = true := by
  decide +kernel

theorem hsX_45 : ∀ i < 6, ∀ s ∈ oslX45 i, repsPart (cfg (gpX45.map fun c => (c, c)) (FXof2 (fxX45.map fun t => ((t.1, t.1), t.2, t.2))) cgX45 cgX45) oAX45 oRX45 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_45_0
  · simp only [oslX45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_45_1
  · simp only [oslX45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_45_2
  · simp only [oslX45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_45_3
  · simp only [oslX45, List.not_mem_nil] at hs
  · simp only [oslX45, List.not_mem_nil] at hs

theorem centX_45 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 45 []) = repXP (xW.getD 45 []) * h.1} ≤ xB.getD 45 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_45 oslX45 covX_45 hsX_45

theorem repXC_45 : repXC (xW.getD 45 []) = cgX45 := repXC_of_classOK4X classOKX_45

end CFSG.LeanEval.Ore.Fi22S
