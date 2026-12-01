module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_14 : classOK4 memK (clsWA.getD 14 []) (clsWB.getD 14 []) 4 cg14 gp14 fx14
    oA14 oR14 oG14 oF14 (clsCent.getD 14 0) = true := by
  decide +kernel

theorem cov_14 : ∀ i < 6, covOK (oR14.getD i []).length 0 (osl14 i) = true := by
  decide +kernel

theorem hs_14 : ∀ i < 6, ∀ s ∈ osl14 i, repsPart (cfg (gp14.map fun c => (c, c)) (FXof2 (fx14.map fun t => ((t.1, t.1), t.2, t.2))) cg14 cg14) oA14 oR14 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_0
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_1
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_2
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_3
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_4
  · simp only [osl14, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_14_5

theorem cent_le_14 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 14 []) (clsWB.getD 14 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 14 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_14 osl14 cov_14 hs_14

theorem repC_14 : repC (clsWA.getD 14 []) (clsWB.getD 14 []) = cg14 := repC_of_classOK4 classOK_14

end CFSG.LeanEval.Ore.Fi22S
