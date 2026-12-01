module

public import LeanEval.Ore.Sporadic.ThM.WordNorm
public import LeanEval.Ore.Sporadic.ThM.Inst12a
public import LeanEval.Ore.Sporadic.ThM.Inst12b

/-!
# Th, Ore: `r_c12b = r_c12a⁻¹`

The representatives of the classes 12a and 12b are mutually inverse, via a word-normal-form check.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

theorem norm_c12b : normW W_c12b = normW (invW W_c12a) := by decide +kernel

theorem r_c12b_eq_inv : r_c12b = r_c12a⁻¹ := by
  rw [r_c12b, r_c12a, ← map_inv, wordProd_eq_inv_of_norm norm_c12b]

end CFSG.LeanEval.Ore.ThM
