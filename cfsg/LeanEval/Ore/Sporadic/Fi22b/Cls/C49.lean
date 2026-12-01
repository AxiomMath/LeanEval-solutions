module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO49D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO49_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO49_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO49_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_49 : classOK4 memK (clsWA.getD 49 []) (clsWB.getD 49 []) 12 cg49 gp49 fx49
    oA49 oR49 oG49 oF49 (clsCent.getD 49 0) = true := by
  decide +kernel

theorem cov_49 : ∀ i < 6, covOK (oR49.getD i []).length 0 (osl49 i) = true := by
  decide +kernel

theorem hs_49 : ∀ i < 6, ∀ s ∈ osl49 i, repsPart (cfg (gp49.map fun c => (c, c)) (FXof2 (fx49.map fun t => ((t.1, t.1), t.2, t.2))) cg49 cg49) oA49 oR49 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl49, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_49_0
  · simp only [osl49, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_49_1
  · simp only [osl49, List.not_mem_nil] at hs
  · simp only [osl49, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_49_2
  · simp only [osl49, List.not_mem_nil] at hs
  · simp only [osl49, List.not_mem_nil] at hs

theorem cent_le_49 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 49 []) (clsWB.getD 49 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 49 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_49 osl49 cov_49 hs_49

theorem repC_49 : repC (clsWA.getD 49 []) (clsWB.getD 49 []) = cg49 := repC_of_classOK4 classOK_49

end CFSG.LeanEval.Ore.Fi22S
