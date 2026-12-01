module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO36D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO36_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO36_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO36_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_36 : classOK4 memK (clsWA.getD 36 []) (clsWB.getD 36 []) 6 cg36 gp36 fx36
    oA36 oR36 oG36 oF36 (clsCent.getD 36 0) = true := by
  decide +kernel

theorem cov_36 : ∀ i < 6, covOK (oR36.getD i []).length 0 (osl36 i) = true := by
  decide +kernel

theorem hs_36 : ∀ i < 6, ∀ s ∈ osl36 i, repsPart (cfg (gp36.map fun c => (c, c)) (FXof2 (fx36.map fun t => ((t.1, t.1), t.2, t.2))) cg36 cg36) oA36 oR36 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_36_0
  · simp only [osl36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_36_1
  · simp only [osl36, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_36_2
  · simp only [osl36, List.not_mem_nil] at hs
  · simp only [osl36, List.not_mem_nil] at hs
  · simp only [osl36, List.not_mem_nil] at hs

theorem cent_le_36 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 36 []) (clsWB.getD 36 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 36 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_36 osl36 cov_36 hs_36

theorem repC_36 : repC (clsWA.getD 36 []) (clsWB.getD 36 []) = cg36 := repC_of_classOK4 classOK_36

end CFSG.LeanEval.Ore.Fi22S
