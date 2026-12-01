module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO7_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_7 : classOK4 memK (clsWA.getD 7 []) (clsWB.getD 7 []) 3 cg7 gp7 fx7
    oA7 oR7 oG7 oF7 (clsCent.getD 7 0) = true := by
  decide +kernel

theorem cov_7 : ∀ i < 6, covOK (oR7.getD i []).length 0 (osl7 i) = true := by
  decide +kernel

theorem hs_7 : ∀ i < 6, ∀ s ∈ osl7 i, repsPart (cfg (gp7.map fun c => (c, c)) (FXof2 (fx7.map fun t => ((t.1, t.1), t.2, t.2))) cg7 cg7) oA7 oR7 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_0
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_1
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_2
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_3
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_4
  · simp only [osl7, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_7_5

theorem cent_le_7 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 7 []) (clsWB.getD 7 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 7 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_7 osl7 cov_7 hs_7

theorem repC_7 : repC (clsWA.getD 7 []) (clsWB.getD 7 []) = cg7 := repC_of_classOK4 classOK_7

end CFSG.LeanEval.Ore.Fi22S
