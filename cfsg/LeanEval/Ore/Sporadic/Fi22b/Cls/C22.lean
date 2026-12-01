module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO22D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO22_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_22 : classOK4 memK (clsWA.getD 22 []) (clsWB.getD 22 []) 24 cg22 gp22 fx22
    oA22 oR22 oG22 oF22 (clsCent.getD 22 0) = true := by
  decide +kernel

theorem cov_22 : ∀ i < 6, covOK (oR22.getD i []).length 0 (osl22 i) = true := by
  decide +kernel

theorem hs_22 : ∀ i < 6, ∀ s ∈ osl22 i, repsPart (cfg (gp22.map fun c => (c, c)) (FXof2 (fx22.map fun t => ((t.1, t.1), t.2, t.2))) cg22 cg22) oA22 oR22 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl22, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_22_0
  · simp only [osl22, List.not_mem_nil] at hs
  · simp only [osl22, List.not_mem_nil] at hs
  · simp only [osl22, List.not_mem_nil] at hs
  · simp only [osl22, List.not_mem_nil] at hs
  · simp only [osl22, List.not_mem_nil] at hs

theorem cent_le_22 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 22 []) (clsWB.getD 22 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 22 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_22 osl22 cov_22 hs_22

theorem repC_22 : repC (clsWA.getD 22 []) (clsWB.getD 22 []) = cg22 := repC_of_classOK4 classOK_22

end CFSG.LeanEval.Ore.Fi22S
