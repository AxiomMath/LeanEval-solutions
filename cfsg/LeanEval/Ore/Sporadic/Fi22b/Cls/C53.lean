module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_53 : ∀ i < 6, forestOK (cfg (gp53.map fun c => (c, c)) (FXof2 (fx53.map fun t => ((t.1, t.1), t.2, t.2))) cg53 cg53) oA53 i (oR53.getD i []) (oG53.getD i []) (oF53.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_53_0
  · exact hfor_53_1
  · exact hfor_53_2
  · exact hfor_53_3
  · exact hfor_53_4
  · exact hfor_53_5

theorem cov_53 : ∀ i < 6, covOK (oR53.getD i []).length 0 (osl53 i) = true := by
  decide +kernel

theorem hs_53 : ∀ i < 6, ∀ s ∈ osl53 i, repsPart (cfg (gp53.map fun c => (c, c)) (FXof2 (fx53.map fun t => ((t.1, t.1), t.2, t.2))) cg53 cg53) oA53 oR53 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl53, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_53_0
  · simp only [osl53, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_53_1
  · simp only [osl53, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_53_2
  · simp only [osl53, List.not_mem_nil] at hs
  · simp only [osl53, List.not_mem_nil] at hs
  · simp only [osl53, List.not_mem_nil] at hs

theorem cent_le_53 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 53 []) (clsWB.getD 53 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 53 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_53 hpw_53 hfx_53 hb_53 hgm_53 hgr_53 hfor_53 osl53 cov_53 hs_53

theorem repC_53 : repC (clsWA.getD 53 []) (clsWB.getD 53 []) = cg53 := beq_iff_eq.1 hrc_53

end CFSG.LeanEval.Ore.Fi22S
