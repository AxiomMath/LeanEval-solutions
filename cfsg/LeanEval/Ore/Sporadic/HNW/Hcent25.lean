module

public import LeanEval.Ore.Sporadic.HNK.SC25aAll
public import LeanEval.Ore.Sporadic.HNK.ST25a25bAll
public import LeanEval.Ore.Sporadic.HNK.Checked
public import LeanEval.Ore.Sporadic.HNW.ScanGlue
public import LeanEval.Ore.Sporadic.HND.Inputs

/-!
# HN: `HND.hcent_25a` and `HND.hcent_25b`

`25a`: the kernel scan `SC25a_cent` (7235ace5's `HNK` scan on the 1 140 000-point chain, 380 chunks, alive count 25),
transported to `repP ⟨45, _⟩`; `25b = 25a²` has the same centraliser (`Cent25.cent_25b_of_25a`).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

theorem repW_45' : repW ⟨45, by decide⟩ = HNK.rC25a := by decide +kernel

theorem hcent_25a_core :
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨45, by decide⟩)} : Set PH)) ≤ 25 := by
  refine HNK.SC25a_cent HNK.facts _ ?_
  rw [coe_wordPH, wordPerm_eq_lp _ (by rw [repW_45']; decide +kernel), repW_45']
  rfl

theorem hcent_25a' : Nat.card (Subgroup.centralizer {repP ⟨45, by norm_num⟩}) ≤ cTab ⟨45, by norm_num⟩ := by
  rw [cTab_45]; exact hcent_25a_core

theorem hcent_25b' : Nat.card (Subgroup.centralizer {repP ⟨46, by norm_num⟩}) ≤ cTab ⟨46, by norm_num⟩ := by
  rw [cTab_46]; exact cent_25b_of_25a hcent_25a_core

theorem repW_46' : repW ⟨46, by decide⟩ = HNK.r1T25a25b := by decide +kernel
theorem repW_45'' : repW ⟨45, by decide⟩ = HNK.r2T25a25b := by decide +kernel

theorem hnc_25a_25b' : ¬ IsConj (repP ⟨45, by norm_num⟩) (repP ⟨46, by norm_num⟩) := by
  intro h
  refine HNK.ST25a25b_noconj HNK.facts (repP ⟨46, by norm_num⟩) (repP ⟨45, by norm_num⟩) ?_ ?_ h.symm
  · show (wordPH (repW ⟨46, by decide⟩) : Equiv.Perm X) = _
    rw [coe_wordPH, wordPerm_eq_lp _ (by rw [repW_46']; decide +kernel), repW_46']
    rfl
  · show (wordPH (repW ⟨45, by decide⟩) : Equiv.Perm X) = _
    rw [coe_wordPH, wordPerm_eq_lp _ (by rw [repW_45'']; decide +kernel), repW_45'']
    rfl

end CFSG.LeanEval.Ore.HNW
