module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO4D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO4_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO4_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_4 : classOK4 memK (clsWA.getD 4 []) (clsWB.getD 4 []) 22 cg4 gp4 fx4
    oA4 oR4 oG4 oF4 (clsCent.getD 4 0) = true := by
  decide +kernel

theorem cov_4 : ∀ i < 6, covOK (oR4.getD i []).length 0 (osl4 i) = true := by
  decide +kernel

theorem hs_4 : ∀ i < 6, ∀ s ∈ osl4 i, repsPart (cfg (gp4.map fun c => (c, c)) (FXof2 (fx4.map fun t => ((t.1, t.1), t.2, t.2))) cg4 cg4) oA4 oR4 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_4_0
  · simp only [osl4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_4_1
  · simp only [osl4, List.not_mem_nil] at hs
  · simp only [osl4, List.not_mem_nil] at hs
  · simp only [osl4, List.not_mem_nil] at hs
  · simp only [osl4, List.not_mem_nil] at hs

theorem cent_le_4 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 4 []) (clsWB.getD 4 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 4 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_4 osl4 cov_4 hs_4

theorem repC_4 : repC (clsWA.getD 4 []) (clsWB.getD 4 []) = cg4 := repC_of_classOK4 classOK_4

end CFSG.LeanEval.Ore.Fi22S
