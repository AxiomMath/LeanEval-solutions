module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO28D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO28_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO28_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_28 : classOK4 memK (clsWA.getD 28 []) (clsWB.getD 28 []) 13 cg28 gp28 fx28
    oA28 oR28 oG28 oF28 (clsCent.getD 28 0) = true := by
  decide +kernel

theorem cov_28 : ∀ i < 6, covOK (oR28.getD i []).length 0 (osl28 i) = true := by
  decide +kernel

theorem hs_28 : ∀ i < 6, ∀ s ∈ osl28 i, repsPart (cfg (gp28.map fun c => (c, c)) (FXof2 (fx28.map fun t => ((t.1, t.1), t.2, t.2))) cg28 cg28) oA28 oR28 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl28, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_28_0
  · simp only [osl28, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_28_1
  · simp only [osl28, List.not_mem_nil] at hs
  · simp only [osl28, List.not_mem_nil] at hs
  · simp only [osl28, List.not_mem_nil] at hs
  · simp only [osl28, List.not_mem_nil] at hs

theorem cent_le_28 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 28 []) (clsWB.getD 28 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 28 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_28 osl28 cov_28 hs_28

theorem repC_28 : repC (clsWA.getD 28 []) (clsWB.getD 28 []) = cg28 := repC_of_classOK4 classOK_28

end CFSG.LeanEval.Ore.Fi22S
