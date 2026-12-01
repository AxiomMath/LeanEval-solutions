module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.Th3B.Rep9a
public import LeanEval.Ore.Sporadic.Th3B.Rep9b
public import LeanEval.Ore.Sporadic.Th3B.Rep9c

/-!
# Th, Ore: `9a`, `9b`, `9c` from the 3B-chain representatives

`Th3B.rep9a/b/c` (words in `x1J, x2J`, `rep^3 = zJ`) have order 9 and centraliser bounds `5832, 729, 162`
(`Th3B.cent_9a/b/c`: `|C(zJ)|/#conjugates` under `E = ⟨c1, c2⟩`).
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th

theorem rep_9a_spec : RepSpec 14 (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using CFSG.LeanEval.Ore.Th3B.order_9a
  · have h1 := card_cent_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using CFSG.LeanEval.Ore.Th3B.cent_9a

theorem rep_9a : HasRep 14 := ⟨_, rep_9a_spec⟩

theorem rep_9b_spec : RepSpec 15 (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using CFSG.LeanEval.Ore.Th3B.order_9b
  · have h1 := card_cent_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using CFSG.LeanEval.Ore.Th3B.cent_9b

theorem rep_9b : HasRep 15 := ⟨_, rep_9b_spec⟩

theorem rep_9c_spec : RepSpec 16 (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using CFSG.LeanEval.Ore.Th3B.order_9c
  · have h1 := card_cent_thEquivJ (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using CFSG.LeanEval.Ore.Th3B.cent_9c

theorem rep_9c : HasRep 16 := ⟨_, rep_9c_spec⟩

end CFSG.LeanEval.Ore.ThD
