module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_15 : classOK4 memK (clsWA.getD 15 []) (clsWB.getD 15 []) 6 cg15 gp15 fx15
    oA15 oR15 oG15 oF15 (clsCent.getD 15 0) = true := by
  decide +kernel

theorem cov_15 : ∀ i < 6, covOK (oR15.getD i []).length 0 (osl15 i) = true := by
  decide +kernel

theorem hs_15 : ∀ i < 6, ∀ s ∈ osl15 i, repsPart (cfg (gp15.map fun c => (c, c)) (FXof2 (fx15.map fun t => ((t.1, t.1), t.2, t.2))) cg15 cg15) oA15 oR15 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_15_0
  · simp only [osl15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_15_1
  · simp only [osl15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_15_2
  · simp only [osl15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_15_3
  · simp only [osl15, List.not_mem_nil] at hs
  · simp only [osl15, List.not_mem_nil] at hs

theorem cent_le_15 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 15 []) (clsWB.getD 15 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 15 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_15 osl15 cov_15 hs_15

theorem repC_15 : repC (clsWA.getD 15 []) (clsWB.getD 15 []) = cg15 := repC_of_classOK4 classOK_15

end CFSG.LeanEval.Ore.Fi22S
