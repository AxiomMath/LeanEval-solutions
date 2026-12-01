module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO56D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO56_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO56_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO56_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_56 : classOK4 memK (clsWA.getD 56 []) (clsWB.getD 56 []) 8 cg56 gp56 fx56
    oA56 oR56 oG56 oF56 (clsCent.getD 56 0) = true := by
  decide +kernel

theorem cov_56 : ∀ i < 6, covOK (oR56.getD i []).length 0 (osl56 i) = true := by
  decide +kernel

theorem hs_56 : ∀ i < 6, ∀ s ∈ osl56 i, repsPart (cfg (gp56.map fun c => (c, c)) (FXof2 (fx56.map fun t => ((t.1, t.1), t.2, t.2))) cg56 cg56) oA56 oR56 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl56, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_56_0
  · simp only [osl56, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_56_1
  · simp only [osl56, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_56_2
  · simp only [osl56, List.not_mem_nil] at hs
  · simp only [osl56, List.not_mem_nil] at hs
  · simp only [osl56, List.not_mem_nil] at hs

theorem cent_le_56 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 56 []) (clsWB.getD 56 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 56 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_56 osl56 cov_56 hs_56

theorem repC_56 : repC (clsWA.getD 56 []) (clsWB.getD 56 []) = cg56 := repC_of_classOK4 classOK_56

end CFSG.LeanEval.Ore.Fi22S
