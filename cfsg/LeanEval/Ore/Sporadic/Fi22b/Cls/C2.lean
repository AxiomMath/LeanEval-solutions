module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO2D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO2_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO2_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_2 : classOK4 memK (clsWA.getD 2 []) (clsWB.getD 2 []) 11 cg2 gp2 fx2
    oA2 oR2 oG2 oF2 (clsCent.getD 2 0) = true := by
  decide +kernel

theorem cov_2 : ∀ i < 6, covOK (oR2.getD i []).length 0 (osl2 i) = true := by
  decide +kernel

theorem hs_2 : ∀ i < 6, ∀ s ∈ osl2 i, repsPart (cfg (gp2.map fun c => (c, c)) (FXof2 (fx2.map fun t => ((t.1, t.1), t.2, t.2))) cg2 cg2) oA2 oR2 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_2_0
  · simp only [osl2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_2_1
  · simp only [osl2, List.not_mem_nil] at hs
  · simp only [osl2, List.not_mem_nil] at hs
  · simp only [osl2, List.not_mem_nil] at hs
  · simp only [osl2, List.not_mem_nil] at hs

theorem cent_le_2 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 2 []) (clsWB.getD 2 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 2 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_2 osl2 cov_2 hs_2

theorem repC_2 : repC (clsWA.getD 2 []) (clsWB.getD 2 []) = cg2 := repC_of_classOK4 classOK_2

end CFSG.LeanEval.Ore.Fi22S
