module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_62 : ∀ i < 6, forestOK (cfg (gp62.map fun c => (c, c)) (FXof2 (fx62.map fun t => ((t.1, t.1), t.2, t.2))) cg62 cg62) oA62 i (oR62.getD i []) (oG62.getD i []) (oF62.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_62_0
  · exact hfor_62_1
  · exact hfor_62_2
  · exact hfor_62_3
  · exact hfor_62_4
  · exact hfor_62_5

theorem cov_62 : ∀ i < 6, covOK (oR62.getD i []).length 0 (osl62 i) = true := by
  decide +kernel

theorem hs_62 : ∀ i < 6, ∀ s ∈ osl62 i, repsPart (cfg (gp62.map fun c => (c, c)) (FXof2 (fx62.map fun t => ((t.1, t.1), t.2, t.2))) cg62 cg62) oA62 oR62 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl62, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_62_0
  · simp only [osl62, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_62_1
  · simp only [osl62, List.not_mem_nil] at hs
  · simp only [osl62, List.not_mem_nil] at hs
  · simp only [osl62, List.not_mem_nil] at hs
  · simp only [osl62, List.not_mem_nil] at hs

theorem cent_le_62 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 62 []) (clsWB.getD 62 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 62 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_62 hpw_62 hfx_62 hb_62 hgm_62 hgr_62 hfor_62 osl62 cov_62 hs_62

theorem repC_62 : repC (clsWA.getD 62 []) (clsWB.getD 62 []) = cg62 := beq_iff_eq.1 hrc_62

end CFSG.LeanEval.Ore.Fi22S
