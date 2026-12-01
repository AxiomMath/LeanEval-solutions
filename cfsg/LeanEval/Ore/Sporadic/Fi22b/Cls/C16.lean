module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO16D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO16_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO16_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_16 : classOK4 memK (clsWA.getD 16 []) (clsWB.getD 16 []) 12 cg16 gp16 fx16
    oA16 oR16 oG16 oF16 (clsCent.getD 16 0) = true := by
  decide +kernel

theorem cov_16 : ∀ i < 6, covOK (oR16.getD i []).length 0 (osl16 i) = true := by
  decide +kernel

theorem hs_16 : ∀ i < 6, ∀ s ∈ osl16 i, repsPart (cfg (gp16.map fun c => (c, c)) (FXof2 (fx16.map fun t => ((t.1, t.1), t.2, t.2))) cg16 cg16) oA16 oR16 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_16_0
  · simp only [osl16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_16_1
  · simp only [osl16, List.not_mem_nil] at hs
  · simp only [osl16, List.not_mem_nil] at hs
  · simp only [osl16, List.not_mem_nil] at hs
  · simp only [osl16, List.not_mem_nil] at hs

theorem cent_le_16 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 16 []) (clsWB.getD 16 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 16 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_16 osl16 cov_16 hs_16

theorem repC_16 : repC (clsWA.getD 16 []) (clsWB.getD 16 []) = cg16 := repC_of_classOK4 classOK_16

end CFSG.LeanEval.Ore.Fi22S
