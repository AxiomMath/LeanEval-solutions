module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO41D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO41_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO41_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO41_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO41_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_41 : classOK4 memK (clsWA.getD 41 []) (clsWB.getD 41 []) 6 cg41 gp41 fx41
    oA41 oR41 oG41 oF41 (clsCent.getD 41 0) = true := by
  decide +kernel

theorem cov_41 : ∀ i < 6, covOK (oR41.getD i []).length 0 (osl41 i) = true := by
  decide +kernel

theorem hs_41 : ∀ i < 6, ∀ s ∈ osl41 i, repsPart (cfg (gp41.map fun c => (c, c)) (FXof2 (fx41.map fun t => ((t.1, t.1), t.2, t.2))) cg41 cg41) oA41 oR41 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_41_0
  · simp only [osl41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_41_1
  · simp only [osl41, List.not_mem_nil] at hs
  · simp only [osl41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_41_2
  · simp only [osl41, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_41_3
  · simp only [osl41, List.not_mem_nil] at hs

theorem cent_le_41 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 41 []) (clsWB.getD 41 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 41 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_41 osl41 cov_41 hs_41

theorem repC_41 : repC (clsWA.getD 41 []) (clsWB.getD 41 []) = cg41 := repC_of_classOK4 classOK_41

end CFSG.LeanEval.Ore.Fi22S
