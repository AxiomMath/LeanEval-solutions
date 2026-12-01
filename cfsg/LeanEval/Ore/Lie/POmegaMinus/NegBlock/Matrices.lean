module

public import LeanEval.Ore.Lie.POmegaMinus.Perm
public import LeanEval.Ore.Lie.POmegaMinus.IsoG
public import LeanEval.Ore.Lie.POmegaMinus.Form

/-!
# The matrices `x`, `y` with `y x y⁻¹ = -x` (odd characteristic, `4c - b²` a square, `m = k + k`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] (b c d : K)

/-- Signs `+1` on the first `k` planes, `-1` on the last `k`. -/
@[expose] def sgn (k : ℕ) : Fin (k + k) → K := Fin.addCases (fun _ => 1) (fun _ => -1)

/-- The involution swapping the two halves. -/
@[expose] def sig (k : ℕ) : Fin (k + k) → Fin (k + k) :=
  Fin.addCases (fun i => Fin.natAdd k i) (fun i => Fin.castAdd k i)

theorem sig_sig (k : ℕ) (j : Fin (k + k)) : sig k (sig k j) = j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [sig, Fin.addCases_left, Fin.addCases_right]

theorem sgn_sig (k : ℕ) (j : Fin (k + k)) : sgn (K := K) k (sig k j) = - sgn k j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [sig, sgn, Fin.addCases_left, Fin.addCases_right, neg_neg]

theorem sgn_mul_self (k : ℕ) (j : Fin (k + k)) : sgn (K := K) k j * sgn k j = 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [sgn, Fin.addCases_left, Fin.addCases_right] <;> ring

/-- The rotation of order 4 of the anisotropic plane. -/
@[expose] def Rm : Matrix (Fin 2) (Fin 2) K := !![-b / d, -2 * c / d; 2 / d, b / d]

/-- The reflection (conjugation) of the anisotropic plane. -/
@[expose] def rhm : Matrix (Fin 2) (Fin 2) K := !![1, b; 0, -1]

variable {b c d}

theorem Rm_sq (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) : Rm b c d * Rm b c d = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first | ring1 | linear_combination hdd | linear_combination (-1 : K) * hdd | linear_combination 2 * hdd | linear_combination (-2 : K) * hdd | linear_combination 4 * hdd | linear_combination (-4 : K) * hdd

theorem rhm_sq : rhm b * rhm b = (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhm, Matrix.mul_apply, Fin.sum_univ_two]

theorem rhm_Rm (hd : d ≠ 0) : rhm b * Rm b c d = - (Rm b c d * rhm b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhm, Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem det_Rm (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) : (Rm b c d).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [Rm]
  field_simp
  linear_combination (-1 : K) * hdd

theorem det_rhm : (rhm b).det = (-1 : K) := by
  rw [Matrix.det_fin_two]; simp [rhm]

end CFSG.LeanEval.Ore.OmegaMinus
