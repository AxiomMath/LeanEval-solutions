module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO5D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO5_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO5_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_5 : classOK4 memK (clsWA.getD 5 []) (clsWB.getD 5 []) 22 cg5 gp5 fx5
    oA5 oR5 oG5 oF5 (clsCent.getD 5 0) = true := by
  decide +kernel

theorem cov_5 : ∀ i < 6, covOK (oR5.getD i []).length 0 (osl5 i) = true := by
  decide +kernel

theorem hs_5 : ∀ i < 6, ∀ s ∈ osl5 i, repsPart (cfg (gp5.map fun c => (c, c)) (FXof2 (fx5.map fun t => ((t.1, t.1), t.2, t.2))) cg5 cg5) oA5 oR5 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_5_0
  · simp only [osl5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_5_1
  · simp only [osl5, List.not_mem_nil] at hs
  · simp only [osl5, List.not_mem_nil] at hs
  · simp only [osl5, List.not_mem_nil] at hs
  · simp only [osl5, List.not_mem_nil] at hs

theorem cent_le_5 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 5 []) (clsWB.getD 5 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 5 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_5 osl5 cov_5 hs_5

theorem repC_5 : repC (clsWA.getD 5 []) (clsWB.getD 5 []) = cg5 := repC_of_classOK4 classOK_5

end CFSG.LeanEval.Ore.Fi22S
