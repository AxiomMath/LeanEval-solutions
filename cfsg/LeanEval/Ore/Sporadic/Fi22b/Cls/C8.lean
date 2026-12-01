module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_8 : classOK4 memK (clsWA.getD 8 []) (clsWB.getD 8 []) 4 cg8 gp8 fx8
    oA8 oR8 oG8 oF8 (clsCent.getD 8 0) = true := by
  decide +kernel

theorem cov_8 : ∀ i < 6, covOK (oR8.getD i []).length 0 (osl8 i) = true := by
  decide +kernel

theorem hs_8 : ∀ i < 6, ∀ s ∈ osl8 i, repsPart (cfg (gp8.map fun c => (c, c)) (FXof2 (fx8.map fun t => ((t.1, t.1), t.2, t.2))) cg8 cg8) oA8 oR8 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_0
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_1
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_2
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_3
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_4
  · simp only [osl8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_8_5

theorem cent_le_8 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 8 []) (clsWB.getD 8 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 8 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_8 osl8 cov_8 hs_8

theorem repC_8 : repC (clsWA.getD 8 []) (clsWB.getD 8 []) = cg8 := repC_of_classOK4 classOK_8

end CFSG.LeanEval.Ore.Fi22S
