module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23_R4

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_23 : classOK4 memK (clsWA.getD 23 []) (clsWB.getD 23 []) 6 cg23 gp23 fx23
    oA23 oR23 oG23 oF23 (clsCent.getD 23 0) = true := by
  decide +kernel

theorem cov_23 : ∀ i < 6, covOK (oR23.getD i []).length 0 (osl23 i) = true := by
  decide +kernel

theorem hs_23 : ∀ i < 6, ∀ s ∈ osl23 i, repsPart (cfg (gp23.map fun c => (c, c)) (FXof2 (fx23.map fun t => ((t.1, t.1), t.2, t.2))) cg23 cg23) oA23 oR23 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_23_0
  · simp only [osl23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_23_1
  · simp only [osl23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_23_2
  · simp only [osl23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_23_3
  · simp only [osl23, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_23_4
  · simp only [osl23, List.not_mem_nil] at hs

theorem cent_le_23 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 23 []) (clsWB.getD 23 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 23 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_23 osl23 cov_23 hs_23

theorem repC_23 : repC (clsWA.getD 23 []) (clsWB.getD 23 []) = cg23 := repC_of_classOK4 classOK_23

end CFSG.LeanEval.Ore.Fi22S
