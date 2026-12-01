module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_21 : classOK4 memK (clsWA.getD 21 []) (clsWB.getD 21 []) 8 cg21 gp21 fx21
    oA21 oR21 oG21 oF21 (clsCent.getD 21 0) = true := by
  decide +kernel

theorem cov_21 : ∀ i < 6, covOK (oR21.getD i []).length 0 (osl21 i) = true := by
  decide +kernel

theorem hs_21 : ∀ i < 6, ∀ s ∈ osl21 i, repsPart (cfg (gp21.map fun c => (c, c)) (FXof2 (fx21.map fun t => ((t.1, t.1), t.2, t.2))) cg21 cg21) oA21 oR21 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_21_0
  · simp only [osl21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_21_1
  · simp only [osl21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_21_2
  · simp only [osl21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_21_3
  · simp only [osl21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_21_4
  · simp only [osl21, List.not_mem_nil] at hs

theorem cent_le_21 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 21 []) (clsWB.getD 21 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 21 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_21 osl21 cov_21 hs_21

theorem repC_21 : repC (clsWA.getD 21 []) (clsWB.getD 21 []) = cg21 := repC_of_classOK4 classOK_21

end CFSG.LeanEval.Ore.Fi22S
