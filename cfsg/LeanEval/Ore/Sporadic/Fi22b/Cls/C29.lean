module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO29D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO29_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO29_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_29 : classOK4 memK (clsWA.getD 29 []) (clsWB.getD 29 []) 13 cg29 gp29 fx29
    oA29 oR29 oG29 oF29 (clsCent.getD 29 0) = true := by
  decide +kernel

theorem cov_29 : ∀ i < 6, covOK (oR29.getD i []).length 0 (osl29 i) = true := by
  decide +kernel

theorem hs_29 : ∀ i < 6, ∀ s ∈ osl29 i, repsPart (cfg (gp29.map fun c => (c, c)) (FXof2 (fx29.map fun t => ((t.1, t.1), t.2, t.2))) cg29 cg29) oA29 oR29 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl29, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_29_0
  · simp only [osl29, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_29_1
  · simp only [osl29, List.not_mem_nil] at hs
  · simp only [osl29, List.not_mem_nil] at hs
  · simp only [osl29, List.not_mem_nil] at hs
  · simp only [osl29, List.not_mem_nil] at hs

theorem cent_le_29 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 29 []) (clsWB.getD 29 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 29 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_29 osl29 cov_29 hs_29

theorem repC_29 : repC (clsWA.getD 29 []) (clsWB.getD 29 []) = cg29 := repC_of_classOK4 classOK_29

end CFSG.LeanEval.Ore.Fi22S
