module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_59 : ∀ i < 6, forestOK (cfg (gp59.map fun c => (c, c)) (FXof2 (fx59.map fun t => ((t.1, t.1), t.2, t.2))) cg59 cg59) oA59 i (oR59.getD i []) (oG59.getD i []) (oF59.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_59_0
  · exact hfor_59_1
  · exact hfor_59_2
  · exact hfor_59_3
  · exact hfor_59_4
  · exact hfor_59_5

theorem cov_59 : ∀ i < 6, covOK (oR59.getD i []).length 0 (osl59 i) = true := by
  decide +kernel

theorem hs_59 : ∀ i < 6, ∀ s ∈ osl59 i, repsPart (cfg (gp59.map fun c => (c, c)) (FXof2 (fx59.map fun t => ((t.1, t.1), t.2, t.2))) cg59 cg59) oA59 oR59 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl59, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_59_0
  · simp only [osl59, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_59_1
  · simp only [osl59, List.not_mem_nil] at hs
  · simp only [osl59, List.not_mem_nil] at hs
  · simp only [osl59, List.not_mem_nil] at hs
  · simp only [osl59, List.not_mem_nil] at hs

theorem cent_le_59 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 59 []) (clsWB.getD 59 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 59 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_59 hpw_59 hfx_59 hb_59 hgm_59 hgr_59 hfor_59 osl59 cov_59 hs_59

theorem repC_59 : repC (clsWA.getD 59 []) (clsWB.getD 59 []) = cg59 := beq_iff_eq.1 hrc_59

end CFSG.LeanEval.Ore.Fi22S
