module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO12D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO12_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO12_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_12 : classOK4 memK (clsWA.getD 12 []) (clsWB.getD 12 []) 24 cg12 gp12 fx12
    oA12 oR12 oG12 oF12 (clsCent.getD 12 0) = true := by
  decide +kernel

theorem cov_12 : ∀ i < 6, covOK (oR12.getD i []).length 0 (osl12 i) = true := by
  decide +kernel

theorem hs_12 : ∀ i < 6, ∀ s ∈ osl12 i, repsPart (cfg (gp12.map fun c => (c, c)) (FXof2 (fx12.map fun t => ((t.1, t.1), t.2, t.2))) cg12 cg12) oA12 oR12 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl12, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_12_0
  · simp only [osl12, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_12_1
  · simp only [osl12, List.not_mem_nil] at hs
  · simp only [osl12, List.not_mem_nil] at hs
  · simp only [osl12, List.not_mem_nil] at hs
  · simp only [osl12, List.not_mem_nil] at hs

theorem cent_le_12 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 12 []) (clsWB.getD 12 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 12 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_12 osl12 cov_12 hs_12

theorem repC_12 : repC (clsWA.getD 12 []) (clsWB.getD 12 []) = cg12 := repC_of_classOK4 classOK_12

end CFSG.LeanEval.Ore.Fi22S
