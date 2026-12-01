module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_24 : classOK4 memK (clsWA.getD 24 []) (clsWB.getD 24 []) 4 cg24 gp24 fx24
    oA24 oR24 oG24 oF24 (clsCent.getD 24 0) = true := by
  decide +kernel

theorem cov_24 : ∀ i < 6, covOK (oR24.getD i []).length 0 (osl24 i) = true := by
  decide +kernel

theorem hs_24 : ∀ i < 6, ∀ s ∈ osl24 i, repsPart (cfg (gp24.map fun c => (c, c)) (FXof2 (fx24.map fun t => ((t.1, t.1), t.2, t.2))) cg24 cg24) oA24 oR24 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_0
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_1
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_2
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_3
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_4
  · simp only [osl24, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_24_5

theorem cent_le_24 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 24 []) (clsWB.getD 24 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 24 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_24 osl24 cov_24 hs_24

theorem repC_24 : repC (clsWA.getD 24 []) (clsWB.getD 24 []) = cg24 := repC_of_classOK4 classOK_24

end CFSG.LeanEval.Ore.Fi22S
