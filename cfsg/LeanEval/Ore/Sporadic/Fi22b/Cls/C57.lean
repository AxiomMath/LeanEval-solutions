module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_57 : ∀ i < 6, forestOK (cfg (gp57.map fun c => (c, c)) (FXof2 (fx57.map fun t => ((t.1, t.1), t.2, t.2))) cg57 cg57) oA57 i (oR57.getD i []) (oG57.getD i []) (oF57.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_57_0
  · exact hfor_57_1
  · exact hfor_57_2
  · exact hfor_57_3
  · exact hfor_57_4
  · exact hfor_57_5

theorem cov_57 : ∀ i < 6, covOK (oR57.getD i []).length 0 (osl57 i) = true := by
  decide +kernel

theorem hs_57 : ∀ i < 6, ∀ s ∈ osl57 i, repsPart (cfg (gp57.map fun c => (c, c)) (FXof2 (fx57.map fun t => ((t.1, t.1), t.2, t.2))) cg57 cg57) oA57 oR57 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl57, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_57_0
  · simp only [osl57, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_57_1
  · simp only [osl57, List.not_mem_nil] at hs
  · simp only [osl57, List.not_mem_nil] at hs
  · simp only [osl57, List.not_mem_nil] at hs
  · simp only [osl57, List.not_mem_nil] at hs

theorem cent_le_57 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 57 []) (clsWB.getD 57 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 57 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_57 hpw_57 hfx_57 hb_57 hgm_57 hgr_57 hfor_57 osl57 cov_57 hs_57

theorem repC_57 : repC (clsWA.getD 57 []) (clsWB.getD 57 []) = cg57 := beq_iff_eq.1 hrc_57

end CFSG.LeanEval.Ore.Fi22S
