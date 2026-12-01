module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_33 : ∀ i < 6, forestOK (cfg (gp33.map fun c => (c, c)) (FXof2 (fx33.map fun t => ((t.1, t.1), t.2, t.2))) cg33 cg33) oA33 i (oR33.getD i []) (oG33.getD i []) (oF33.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_33_0
  · exact hfor_33_1
  · exact hfor_33_2
  · exact hfor_33_3
  · exact hfor_33_4
  · exact hfor_33_5

theorem cov_33 : ∀ i < 6, covOK (oR33.getD i []).length 0 (osl33 i) = true := by
  decide +kernel

theorem hs_33 : ∀ i < 6, ∀ s ∈ osl33 i, repsPart (cfg (gp33.map fun c => (c, c)) (FXof2 (fx33.map fun t => ((t.1, t.1), t.2, t.2))) cg33 cg33) oA33 oR33 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl33, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_33_0
  · simp only [osl33, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_33_1
  · simp only [osl33, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_33_2
  · simp only [osl33, List.not_mem_nil] at hs
  · simp only [osl33, List.not_mem_nil] at hs
  · simp only [osl33, List.not_mem_nil] at hs

theorem cent_le_33 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 33 []) (clsWB.getD 33 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 33 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_33 hpw_33 hfx_33 hb_33 hgm_33 hgr_33 hfor_33 osl33 cov_33 hs_33

theorem repC_33 : repC (clsWA.getD 33 []) (clsWB.getD 33 []) = cg33 := beq_iff_eq.1 hrc_33

end CFSG.LeanEval.Ore.Fi22S
