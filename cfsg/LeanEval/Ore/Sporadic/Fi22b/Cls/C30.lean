module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_30 : classOK4 memK (clsWA.getD 30 []) (clsWB.getD 30 []) 5 cg30 gp30 fx30
    oA30 oR30 oG30 oF30 (clsCent.getD 30 0) = true := by
  decide +kernel

theorem cov_30 : ∀ i < 6, covOK (oR30.getD i []).length 0 (osl30 i) = true := by
  decide +kernel

theorem hs_30 : ∀ i < 6, ∀ s ∈ osl30 i, repsPart (cfg (gp30.map fun c => (c, c)) (FXof2 (fx30.map fun t => ((t.1, t.1), t.2, t.2))) cg30 cg30) oA30 oR30 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_30_0
  · simp only [osl30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_30_1
  · simp only [osl30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_30_2
  · simp only [osl30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_30_3
  · simp only [osl30, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_30_4
  · simp only [osl30, List.not_mem_nil] at hs

theorem cent_le_30 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 30 []) (clsWB.getD 30 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 30 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_30 osl30 cov_30 hs_30

theorem repC_30 : repC (clsWA.getD 30 []) (clsWB.getD 30 []) = cg30 := repC_of_classOK4 classOK_30

end CFSG.LeanEval.Ore.Fi22S
