module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_6 : classOK4 memK (clsWA.getD 6 []) (clsWB.getD 6 []) 2 cg6 gp6 fx6
    oA6 oR6 oG6 oF6 (clsCent.getD 6 0) = true := by
  decide +kernel

theorem cov_6 : ∀ i < 6, covOK (oR6.getD i []).length 0 (osl6 i) = true := by
  decide +kernel

theorem hs_6 : ∀ i < 6, ∀ s ∈ osl6 i, repsPart (cfg (gp6.map fun c => (c, c)) (FXof2 (fx6.map fun t => ((t.1, t.1), t.2, t.2))) cg6 cg6) oA6 oR6 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_0
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_1
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_2
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_3
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_4
  · simp only [osl6, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_6_5

theorem cent_le_6 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 6 []) (clsWB.getD 6 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 6 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_6 osl6 cov_6 hs_6

theorem repC_6 : repC (clsWA.getD 6 []) (clsWB.getD 6 []) = cg6 := repC_of_classOK4 classOK_6

end CFSG.LeanEval.Ore.Fi22S
