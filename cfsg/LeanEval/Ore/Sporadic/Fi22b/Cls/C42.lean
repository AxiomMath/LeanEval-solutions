module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_42 : ∀ i < 6, forestOK (cfg (gp42.map fun c => (c, c)) (FXof2 (fx42.map fun t => ((t.1, t.1), t.2, t.2))) cg42 cg42) oA42 i (oR42.getD i []) (oG42.getD i []) (oF42.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_42_0
  · exact hfor_42_1
  · exact hfor_42_2
  · exact hfor_42_3
  · exact hfor_42_4
  · exact hfor_42_5

theorem cov_42 : ∀ i < 6, covOK (oR42.getD i []).length 0 (osl42 i) = true := by
  decide +kernel

theorem hs_42 : ∀ i < 6, ∀ s ∈ osl42 i, repsPart (cfg (gp42.map fun c => (c, c)) (FXof2 (fx42.map fun t => ((t.1, t.1), t.2, t.2))) cg42 cg42) oA42 oR42 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_42_0
  · simp only [osl42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_42_1
  · simp only [osl42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_42_2
  · simp only [osl42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_42_3
  · simp only [osl42, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_42_4
  · simp only [osl42, List.not_mem_nil] at hs

theorem cent_le_42 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 42 []) (clsWB.getD 42 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 42 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_42 hpw_42 hfx_42 hb_42 hgm_42 hgr_42 hfor_42 osl42 cov_42 hs_42

theorem repC_42 : repC (clsWA.getD 42 []) (clsWB.getD 42 []) = cg42 := beq_iff_eq.1 hrc_42

end CFSG.LeanEval.Ore.Fi22S
