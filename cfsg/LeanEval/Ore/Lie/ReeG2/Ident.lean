module

public import LeanEval.Ore.Lie.ReeG2.Bridge

/-!
# Word identities in the Ree group `²G₂`

Kernel-checked identities between root-element words (`wordU`) in characteristic `3`:
`id_WW` (`W² = 1`), the Bruhat relations `id_N1`, `id_N2`, the fusion identity `id_F` and
`id_Bp`, `id_Bm`. Each is reduced by `wordU_eq` to a decidable `wordCheck`, closed by
`decide +kernel`. They feed the non-Borel case of `ReeG2.Main`.
-/

public section
namespace CFSG.LeanEval.Ore.ReeEval

open CFSG.Blueprint.Chevalley CFSG.LieType.Ree

variable (R : Type) [CommRing R]

/-- `(W)²= 1`. -/
theorem id_WW (h3 : (3 : R) = 0) : wordU R Wd * wordU R Wd = 1 := by
  rw [← wordU_append, ← wordU_nil R]
  exact wordU_eq R h3 (by decide +kernel)

/-- N1: `W a W = u₁ W u₁'` with `a = x(0,0,1)`. -/
theorem id_N1 (h3 : (3 : R) = 0) :
    wordU R Wd * wordU R (cw 0 0 1) * wordU R Wd =
      wordU R (cw 1 0 (-1)) * wordU R Wd * wordU R (cw 1 1 0) := by
  simp only [← wordU_append]
  exact wordU_eq R h3 (by decide +kernel)

/-- N2: `W ι x(1,0,0) W = u₂ W u₂'`. -/
theorem id_N2 (h3 : (3 : R) = 0) :
    wordU R Wd * wordU R iw * wordU R (cw 1 0 0) * wordU R Wd =
      wordU R (cw 1 (-1) (-1)) * wordU R Wd * wordU R (cw 1 0 0) := by
  simp only [← wordU_append]
  exact wordU_eq R h3 (by decide +kernel)

/-- Fusion: `c W c⁻¹ = ι W` for `c = a W p⁻¹`. -/
theorem id_F (h3 : (3 : R) = 0) :
    wordU R (cw 0 0 1) * wordU R Wd * wordU R (invW (cw (-1) (-1) 1)) * wordU R Wd *
      wordU R (cw (-1) (-1) 1) * wordU R Wd * wordU R (invW (cw 0 0 1)) =
      wordU R iw * wordU R Wd := by
  simp only [← wordU_append]
  exact wordU_eq R h3 (by decide +kernel)

theorem id_Bp (h3 : (3 : R) = 0) :
    wordU R (cw 0 0 1) * wordU R Wd * wordU R iw * wordU R (cw 0 1 0) * wordU R Wd *
      wordU R (invW (cw 0 0 1)) =
      wordU R (cw 1 1 (-1)) * (wordU R Wd * wordU R (cw 0 (-1) (-1)) * wordU R Wd) := by
  simp only [← wordU_append]
  exact wordU_eq R h3 (by decide +kernel)

theorem id_Bm (h3 : (3 : R) = 0) :
    wordU R (cw 0 0 1) * wordU R Wd * wordU R iw * wordU R (cw 0 (-1) 0) * wordU R Wd *
      wordU R (invW (cw 0 0 1)) =
      wordU R (cw 0 (-1) (-1)) * (wordU R Wd * wordU R (cw (-1) (-1) 0) * wordU R Wd) := by
  simp only [← wordU_append]
  exact wordU_eq R h3 (by decide +kernel)

end CFSG.LeanEval.Ore.ReeEval
