module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37_R5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_37 : classOK4 memK (clsWA.getD 37 []) (clsWB.getD 37 []) 3 cg37 gp37 fx37
    oA37 oR37 oG37 oF37 (clsCent.getD 37 0) = true := by
  decide +kernel

theorem cov_37 : ∀ i < 6, covOK (oR37.getD i []).length 0 (osl37 i) = true := by
  decide +kernel

theorem hs_37 : ∀ i < 6, ∀ s ∈ osl37 i, repsPart (cfg (gp37.map fun c => (c, c)) (FXof2 (fx37.map fun t => ((t.1, t.1), t.2, t.2))) cg37 cg37) oA37 oR37 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_0
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_1
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_2
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_3
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_4
  · simp only [osl37, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_37_5

theorem cent_le_37 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 37 []) (clsWB.getD 37 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 37 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_37 osl37 cov_37 hs_37

theorem repC_37 : repC (clsWA.getD 37 []) (clsWB.getD 37 []) = cg37 := repC_of_classOK4 classOK_37

end CFSG.LeanEval.Ore.Fi22S
