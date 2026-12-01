module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO10D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO10_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO10_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_10 : classOK4 memK (clsWA.getD 10 []) (clsWB.getD 10 []) 8 cg10 gp10 fx10
    oA10 oR10 oG10 oF10 (clsCent.getD 10 0) = true := by
  decide +kernel

theorem cov_10 : ∀ i < 6, covOK (oR10.getD i []).length 0 (osl10 i) = true := by
  decide +kernel

theorem hs_10 : ∀ i < 6, ∀ s ∈ osl10 i, repsPart (cfg (gp10.map fun c => (c, c)) (FXof2 (fx10.map fun t => ((t.1, t.1), t.2, t.2))) cg10 cg10) oA10 oR10 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl10, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_10_0
  · simp only [osl10, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_10_1
  · simp only [osl10, List.not_mem_nil] at hs
  · simp only [osl10, List.not_mem_nil] at hs
  · simp only [osl10, List.not_mem_nil] at hs
  · simp only [osl10, List.not_mem_nil] at hs

theorem cent_le_10 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 10 []) (clsWB.getD 10 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 10 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_10 osl10 cov_10 hs_10

theorem repC_10 : repC (clsWA.getD 10 []) (clsWB.getD 10 []) = cg10 := repC_of_classOK4 classOK_10

end CFSG.LeanEval.Ore.Fi22S
