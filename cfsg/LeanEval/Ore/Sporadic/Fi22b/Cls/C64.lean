module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64_R7

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_64 : classOK4 memK (clsWA.getD 64 []) (clsWB.getD 64 []) 9 cg64 gp64 fx64
    oA64 oR64 oG64 oF64 (clsCent.getD 64 0) = true := by
  decide +kernel

theorem cov_64 : ∀ i < 6, covOK (oR64.getD i []).length 0 (osl64 i) = true := by
  decide +kernel

theorem hs_64 : ∀ i < 6, ∀ s ∈ osl64 i, repsPart (cfg (gp64.map fun c => (c, c)) (FXof2 (fx64.map fun t => ((t.1, t.1), t.2, t.2))) cg64 cg64) oA64 oR64 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl64, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rslice_64_0
    · exact rslice_64_1
    · exact rslice_64_2
    · exact rslice_64_3
    · exact rslice_64_4
    · exact rslice_64_5
  · simp only [osl64, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_64_6
  · simp only [osl64, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_64_7
  · simp only [osl64, List.not_mem_nil] at hs
  · simp only [osl64, List.not_mem_nil] at hs
  · simp only [osl64, List.not_mem_nil] at hs

theorem cent_le_64 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 64 []) (clsWB.getD 64 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 64 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_64 osl64 cov_64 hs_64

theorem repC_64 : repC (clsWA.getD 64 []) (clsWB.getD 64 []) = cg64 := repC_of_classOK4 classOK_64

end CFSG.LeanEval.Ore.Fi22S
