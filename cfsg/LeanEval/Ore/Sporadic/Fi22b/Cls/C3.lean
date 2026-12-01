module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_3 : classOK4 memK (clsWA.getD 3 []) (clsWB.getD 3 []) 2 cg3 gp3 fx3
    oA3 oR3 oG3 oF3 (clsCent.getD 3 0) = true := by
  decide +kernel

theorem cov_3 : ∀ i < 6, covOK (oR3.getD i []).length 0 (osl3 i) = true := by
  decide +kernel

theorem hs_3 : ∀ i < 6, ∀ s ∈ osl3 i, repsPart (cfg (gp3.map fun c => (c, c)) (FXof2 (fx3.map fun t => ((t.1, t.1), t.2, t.2))) cg3 cg3) oA3 oR3 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_0
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_1
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_2
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_3
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_4
  · simp only [osl3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_3_5

theorem cent_le_3 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 3 []) (clsWB.getD 3 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 3 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_3 osl3 cov_3 hs_3

theorem repC_3 : repC (clsWA.getD 3 []) (clsWB.getD 3 []) = cg3 := repC_of_classOK4 classOK_3

end CFSG.LeanEval.Ore.Fi22S
