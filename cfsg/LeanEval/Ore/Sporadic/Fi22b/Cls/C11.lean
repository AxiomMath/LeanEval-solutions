module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO11D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO11_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO11_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO11_R2

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_11 : classOK4 memK (clsWA.getD 11 []) (clsWB.getD 11 []) 12 cg11 gp11 fx11
    oA11 oR11 oG11 oF11 (clsCent.getD 11 0) = true := by
  decide +kernel

theorem cov_11 : ∀ i < 6, covOK (oR11.getD i []).length 0 (osl11 i) = true := by
  decide +kernel

theorem hs_11 : ∀ i < 6, ∀ s ∈ osl11 i, repsPart (cfg (gp11.map fun c => (c, c)) (FXof2 (fx11.map fun t => ((t.1, t.1), t.2, t.2))) cg11 cg11) oA11 oR11 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_11_0
  · simp only [osl11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_11_1
  · simp only [osl11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_11_2
  · simp only [osl11, List.not_mem_nil] at hs
  · simp only [osl11, List.not_mem_nil] at hs
  · simp only [osl11, List.not_mem_nil] at hs

theorem cent_le_11 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 11 []) (clsWB.getD 11 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 11 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_11 osl11 cov_11 hs_11

theorem repC_11 : repC (clsWA.getD 11 []) (clsWB.getD 11 []) = cg11 := repC_of_classOK4 classOK_11

end CFSG.LeanEval.Ore.Fi22S
