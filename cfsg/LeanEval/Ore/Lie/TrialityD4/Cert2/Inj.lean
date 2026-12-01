module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Sound

/-! The 819 points are pairwise distinct as coordinate vectors. -/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.Quasithin

/-- Repacks the first 28 coordinates. -/
def packU (r : ℕ) : ℕ := ((List.range 28).map fun q => (unp r q).toNat * 8 ^ q).sum

theorem packU_rows : ∀ i < 819, packU (rowsP.getD i 0) = rowsP.getD i 0 := by decide +kernel

theorem rowsP_nodup : rowsP.Nodup := by decide +kernel

theorem rows_inj {i j : ℕ} (hi : i < 819) (hj : j < 819)
    (h : ∀ q < 28, unp (rowsP.getD i 0) q = unp (rowsP.getD j 0) q) : i = j := by
  have hp : packU (rowsP.getD i 0) = packU (rowsP.getD j 0) := by
    unfold packU
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [h q (List.mem_range.1 hq)]
  rw [packU_rows i hi, packU_rows j hj] at hp
  have hl := rowsP_length
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hp
  exact (rowsP_nodup.getElem_inj_iff).1 hp

end CFSG.LeanEval.Ore.TrialityD4Cert2
