module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO1D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO1_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO1_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_1 : classOK4 memK (clsWA.getD 1 []) (clsWB.getD 1 []) 11 cg1 gp1 fx1
    oA1 oR1 oG1 oF1 (clsCent.getD 1 0) = true := by
  decide +kernel

theorem cov_1 : ∀ i < 6, covOK (oR1.getD i []).length 0 (osl1 i) = true := by
  decide +kernel

theorem hs_1 : ∀ i < 6, ∀ s ∈ osl1 i, repsPart (cfg (gp1.map fun c => (c, c)) (FXof2 (fx1.map fun t => ((t.1, t.1), t.2, t.2))) cg1 cg1) oA1 oR1 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl1, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_1_0
  · simp only [osl1, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_1_1
  · simp only [osl1, List.not_mem_nil] at hs
  · simp only [osl1, List.not_mem_nil] at hs
  · simp only [osl1, List.not_mem_nil] at hs
  · simp only [osl1, List.not_mem_nil] at hs

theorem cent_le_1 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 1 []) (clsWB.getD 1 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 1 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_1 osl1 cov_1 hs_1

theorem repC_1 : repC (clsWA.getD 1 []) (clsWB.getD 1 []) = cg1 := repC_of_classOK4 classOK_1

end CFSG.LeanEval.Ore.Fi22S
