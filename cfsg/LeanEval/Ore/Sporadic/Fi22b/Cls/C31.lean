module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_31 : ∀ i < 6, forestOK (cfg (gp31.map fun c => (c, c)) (FXof2 (fx31.map fun t => ((t.1, t.1), t.2, t.2))) cg31 cg31) oA31 i (oR31.getD i []) (oG31.getD i []) (oF31.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_31_0
  · exact hfor_31_1
  · exact hfor_31_2
  · exact hfor_31_3
  · exact hfor_31_4
  · exact hfor_31_5

theorem cov_31 : ∀ i < 6, covOK (oR31.getD i []).length 0 (osl31 i) = true := by
  decide +kernel

theorem hs_31 : ∀ i < 6, ∀ s ∈ osl31 i, repsPart (cfg (gp31.map fun c => (c, c)) (FXof2 (fx31.map fun t => ((t.1, t.1), t.2, t.2))) cg31 cg31) oA31 oR31 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_31_0
  · simp only [osl31, List.not_mem_nil] at hs
  · simp only [osl31, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_31_1
  · simp only [osl31, List.not_mem_nil] at hs
  · simp only [osl31, List.not_mem_nil] at hs
  · simp only [osl31, List.not_mem_nil] at hs

theorem cent_le_31 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 31 []) (clsWB.getD 31 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 31 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_31 hpw_31 hfx_31 hb_31 hgm_31 hgr_31 hfor_31 osl31 cov_31 hs_31

theorem repC_31 : repC (clsWA.getD 31 []) (clsWB.getD 31 []) = cg31 := beq_iff_eq.1 hrc_31

end CFSG.LeanEval.Ore.Fi22S
