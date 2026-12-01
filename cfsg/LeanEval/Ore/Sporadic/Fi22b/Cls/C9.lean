module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_9 : classOK4 memK (clsWA.getD 9 []) (clsWB.getD 9 []) 6 cg9 gp9 fx9
    oA9 oR9 oG9 oF9 (clsCent.getD 9 0) = true := by
  decide +kernel

theorem cov_9 : ∀ i < 6, covOK (oR9.getD i []).length 0 (osl9 i) = true := by
  decide +kernel

theorem hs_9 : ∀ i < 6, ∀ s ∈ osl9 i, repsPart (cfg (gp9.map fun c => (c, c)) (FXof2 (fx9.map fun t => ((t.1, t.1), t.2, t.2))) cg9 cg9) oA9 oR9 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_9_0
  · simp only [osl9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_9_1
  · simp only [osl9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_9_2
  · simp only [osl9, List.not_mem_nil] at hs
  · simp only [osl9, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_9_3
  · simp only [osl9, List.not_mem_nil] at hs

theorem cent_le_9 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 9 []) (clsWB.getD 9 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 9 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_9 osl9 cov_9 hs_9

theorem repC_9 : repC (clsWA.getD 9 []) (clsWB.getD 9 []) = cg9 := repC_of_classOK4 classOK_9

end CFSG.LeanEval.Ore.Fi22S
