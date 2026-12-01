module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO19D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO19_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO19_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO19_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_19 : classOK4 memK (clsWA.getD 19 []) (clsWB.getD 19 []) 8 cg19 gp19 fx19
    oA19 oR19 oG19 oF19 (clsCent.getD 19 0) = true := by
  decide +kernel

theorem cov_19 : ∀ i < 6, covOK (oR19.getD i []).length 0 (osl19 i) = true := by
  decide +kernel

theorem hs_19 : ∀ i < 6, ∀ s ∈ osl19 i, repsPart (cfg (gp19.map fun c => (c, c)) (FXof2 (fx19.map fun t => ((t.1, t.1), t.2, t.2))) cg19 cg19) oA19 oR19 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl19, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_19_0
  · simp only [osl19, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_19_1
  · simp only [osl19, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_19_2
  · simp only [osl19, List.not_mem_nil] at hs
  · simp only [osl19, List.not_mem_nil] at hs
  · simp only [osl19, List.not_mem_nil] at hs

theorem cent_le_19 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 19 []) (clsWB.getD 19 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 19 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_19 osl19 cov_19 hs_19

theorem repC_19 : repC (clsWA.getD 19 []) (clsWB.getD 19 []) = cg19 := repC_of_classOK4 classOK_19

end CFSG.LeanEval.Ore.Fi22S
