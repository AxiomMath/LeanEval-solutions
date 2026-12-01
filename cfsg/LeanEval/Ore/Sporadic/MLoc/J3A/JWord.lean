module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Link
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeADefs

/-!
# J3A: `yJ` of a Y442 word as a word in the `kmJ k`
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.Sporadic.Bridge CFSG.Certificates.CosetEnumeration

theorem yJ_word (w : List ℕ) (hl : w.length % 2 = 0) (hw : ∀ c ∈ w, c < 11) :
    yJ (yWordC w hl hw) = wordProd kmJ (kmSchreier (kmOfY w)) := by
  apply kmEquiv.symm.injective
  have h1 := kmEquiv_symm_yJ (yWordC w hl hw)
  rw [coe_yWordC, yKM_evalWord w hw] at h1
  have hl' : (kmOfY w).length % 2 = 0 := by
    rw [kmOfY, List.length_map]; exact hl
  rw [evalWord_kmGen _ hl' (fun x hx => by
    have := kmOfY_lt w x hx; omega)] at h1
  exact Subtype.ext h1

end CFSG.LeanEval.Ore.J3A
