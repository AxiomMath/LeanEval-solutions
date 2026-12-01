module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_63 : ∀ i < 6, forestOK (cfg (gp63.map fun c => (c, c)) (FXof2 (fx63.map fun t => ((t.1, t.1), t.2, t.2))) cg63 cg63) oA63 i (oR63.getD i []) (oG63.getD i []) (oF63.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_63_0
  · exact hfor_63_1
  · exact hfor_63_2
  · exact hfor_63_3
  · exact hfor_63_4
  · exact hfor_63_5

theorem cov_63 : ∀ i < 6, covOK (oR63.getD i []).length 0 (osl63 i) = true := by
  decide +kernel

theorem hs_63 : ∀ i < 6, ∀ s ∈ osl63 i, repsPart (cfg (gp63.map fun c => (c, c)) (FXof2 (fx63.map fun t => ((t.1, t.1), t.2, t.2))) cg63 cg63) oA63 oR63 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl63, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_63_0
  · simp only [osl63, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_63_1
  · simp only [osl63, List.not_mem_nil] at hs
  · simp only [osl63, List.not_mem_nil] at hs
  · simp only [osl63, List.not_mem_nil] at hs
  · simp only [osl63, List.not_mem_nil] at hs

theorem cent_le_63 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 63 []) (clsWB.getD 63 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 63 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_63 hpw_63 hfx_63 hb_63 hgm_63 hgr_63 hfor_63 osl63 cov_63 hs_63

theorem repC_63 : repC (clsWA.getD 63 []) (clsWB.getD 63 []) = cg63 := beq_iff_eq.1 hrc_63

end CFSG.LeanEval.Ore.Fi22S
