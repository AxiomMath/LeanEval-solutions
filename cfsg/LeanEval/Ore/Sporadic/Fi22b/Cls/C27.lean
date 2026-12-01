module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO27D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO27_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO27_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_27 : classOK4 memK (clsWA.getD 27 []) (clsWB.getD 27 []) 21 cg27 gp27 fx27
    oA27 oR27 oG27 oF27 (clsCent.getD 27 0) = true := by
  decide +kernel

theorem cov_27 : ∀ i < 6, covOK (oR27.getD i []).length 0 (osl27 i) = true := by
  decide +kernel

theorem hs_27 : ∀ i < 6, ∀ s ∈ osl27 i, repsPart (cfg (gp27.map fun c => (c, c)) (FXof2 (fx27.map fun t => ((t.1, t.1), t.2, t.2))) cg27 cg27) oA27 oR27 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_27_0
  · simp only [osl27, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_27_1
  · simp only [osl27, List.not_mem_nil] at hs
  · simp only [osl27, List.not_mem_nil] at hs
  · simp only [osl27, List.not_mem_nil] at hs
  · simp only [osl27, List.not_mem_nil] at hs

theorem cent_le_27 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 27 []) (clsWB.getD 27 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 27 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_27 osl27 cov_27 hs_27

theorem repC_27 : repC (clsWA.getD 27 []) (clsWB.getD 27 []) = cg27 := repC_of_classOK4 classOK_27

end CFSG.LeanEval.Ore.Fi22S
