module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO26D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO26_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO26_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO26_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_26 : classOK4 memK (clsWA.getD 26 []) (clsWB.getD 26 []) 7 cg26 gp26 fx26
    oA26 oR26 oG26 oF26 (clsCent.getD 26 0) = true := by
  decide +kernel

theorem cov_26 : ∀ i < 6, covOK (oR26.getD i []).length 0 (osl26 i) = true := by
  decide +kernel

theorem hs_26 : ∀ i < 6, ∀ s ∈ osl26 i, repsPart (cfg (gp26.map fun c => (c, c)) (FXof2 (fx26.map fun t => ((t.1, t.1), t.2, t.2))) cg26 cg26) oA26 oR26 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_26_0
  · simp only [osl26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_26_1
  · simp only [osl26, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_26_2
  · simp only [osl26, List.not_mem_nil] at hs
  · simp only [osl26, List.not_mem_nil] at hs
  · simp only [osl26, List.not_mem_nil] at hs

theorem cent_le_26 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 26 []) (clsWB.getD 26 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 26 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_26 osl26 cov_26 hs_26

theorem repC_26 : repC (clsWA.getD 26 []) (clsWB.getD 26 []) = cg26 := repC_of_classOK4 classOK_26

end CFSG.LeanEval.Ore.Fi22S
