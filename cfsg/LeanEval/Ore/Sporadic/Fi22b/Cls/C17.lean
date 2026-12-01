module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_17 : classOK4 memK (clsWA.getD 17 []) (clsWB.getD 17 []) 2 cg17 gp17 fx17
    oA17 oR17 oG17 oF17 (clsCent.getD 17 0) = true := by
  decide +kernel

theorem cov_17 : ∀ i < 6, covOK (oR17.getD i []).length 0 (osl17 i) = true := by
  decide +kernel

theorem hs_17 : ∀ i < 6, ∀ s ∈ osl17 i, repsPart (cfg (gp17.map fun c => (c, c)) (FXof2 (fx17.map fun t => ((t.1, t.1), t.2, t.2))) cg17 cg17) oA17 oR17 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_0
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_1
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_2
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_3
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_4
  · simp only [osl17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_17_5

theorem cent_le_17 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 17 []) (clsWB.getD 17 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 17 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_17 osl17 cov_17 hs_17

theorem repC_17 : repC (clsWA.getD 17 []) (clsWB.getD 17 []) = cg17 := repC_of_classOK4 classOK_17

end CFSG.LeanEval.Ore.Fi22S
