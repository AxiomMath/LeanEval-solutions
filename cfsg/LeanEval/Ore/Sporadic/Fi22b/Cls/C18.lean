module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_18 : classOK4 memK (clsWA.getD 18 []) (clsWB.getD 18 []) 4 cg18 gp18 fx18
    oA18 oR18 oG18 oF18 (clsCent.getD 18 0) = true := by
  decide +kernel

theorem cov_18 : ∀ i < 6, covOK (oR18.getD i []).length 0 (osl18 i) = true := by
  decide +kernel

theorem hs_18 : ∀ i < 6, ∀ s ∈ osl18 i, repsPart (cfg (gp18.map fun c => (c, c)) (FXof2 (fx18.map fun t => ((t.1, t.1), t.2, t.2))) cg18 cg18) oA18 oR18 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_18_0
  · simp only [osl18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_18_1
  · simp only [osl18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_18_2
  · simp only [osl18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_18_3
  · simp only [osl18, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_18_4
  · simp only [osl18, List.not_mem_nil] at hs

theorem cent_le_18 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 18 []) (clsWB.getD 18 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 18 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_18 osl18 cov_18 hs_18

theorem repC_18 : repC (clsWA.getD 18 []) (clsWB.getD 18 []) = cg18 := repC_of_classOK4 classOK_18

end CFSG.LeanEval.Ore.Fi22S
