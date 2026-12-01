module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_25 : classOK4 memK (clsWA.getD 25 []) (clsWB.getD 25 []) 12 cg25 gp25 fx25
    oA25 oR25 oG25 oF25 (clsCent.getD 25 0) = true := by
  decide +kernel

theorem cov_25 : ∀ i < 6, covOK (oR25.getD i []).length 0 (osl25 i) = true := by
  decide +kernel

theorem hs_25 : ∀ i < 6, ∀ s ∈ osl25 i, repsPart (cfg (gp25.map fun c => (c, c)) (FXof2 (fx25.map fun t => ((t.1, t.1), t.2, t.2))) cg25 cg25) oA25 oR25 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_25_0
  · simp only [osl25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_25_1
  · simp only [osl25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_25_2
  · simp only [osl25, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_25_3
  · simp only [osl25, List.not_mem_nil] at hs
  · simp only [osl25, List.not_mem_nil] at hs

theorem cent_le_25 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 25 []) (clsWB.getD 25 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 25 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_25 osl25 cov_25 hs_25

theorem repC_25 : repC (clsWA.getD 25 []) (clsWB.getD 25 []) = cg25 := repC_of_classOK4 classOK_25

end CFSG.LeanEval.Ore.Fi22S
