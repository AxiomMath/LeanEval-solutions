module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO20D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO20_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO20_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_20 : classOK4 memK (clsWA.getD 20 []) (clsWB.getD 20 []) 12 cg20 gp20 fx20
    oA20 oR20 oG20 oF20 (clsCent.getD 20 0) = true := by
  decide +kernel

theorem cov_20 : ∀ i < 6, covOK (oR20.getD i []).length 0 (osl20 i) = true := by
  decide +kernel

theorem hs_20 : ∀ i < 6, ∀ s ∈ osl20 i, repsPart (cfg (gp20.map fun c => (c, c)) (FXof2 (fx20.map fun t => ((t.1, t.1), t.2, t.2))) cg20 cg20) oA20 oR20 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl20, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_20_0
  · simp only [osl20, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_20_1
  · simp only [osl20, List.not_mem_nil] at hs
  · simp only [osl20, List.not_mem_nil] at hs
  · simp only [osl20, List.not_mem_nil] at hs
  · simp only [osl20, List.not_mem_nil] at hs

theorem cent_le_20 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 20 []) (clsWB.getD 20 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 20 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_20 osl20 cov_20 hs_20

theorem repC_20 : repC (clsWA.getD 20 []) (clsWB.getD 20 []) = cg20 := repC_of_classOK4 classOK_20

end CFSG.LeanEval.Ore.Fi22S
