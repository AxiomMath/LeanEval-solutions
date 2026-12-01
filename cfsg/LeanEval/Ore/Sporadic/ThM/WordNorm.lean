module

public import LeanEval.Ore.Sporadic.ThM.Rep

/-!
# Th, Ore: normalising words in `x y` (`x² = 1`, `y⁶ = 1`)

`normW` cancels `x x` and `y⁶` greedily from the right; `wordProd (normW w) = wordProd w`.  Used to show by
`decide +kernel` that one word equals the formal inverse (`invW`) of another, e.g. `12b = (12a)⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3

@[expose] def pushG : Gen → List Gen → List Gen
  | .x, .x :: t => t
  | .y, .y :: .y :: .y :: .y :: .y :: t => t
  | g, l => g :: l

@[expose] def normW (w : List Gen) : List Gen := w.foldr pushG []

theorem wordProd_cons (g : Gen) (l : List Gen) :
    wordProd (g :: l) = Gen.eval x y g * wordProd l := by
  simp [wordProd]

theorem wordProd_pushG (g : Gen) (l : List Gen) : wordProd (pushG g l) = wordProd (g :: l) := by
  unfold pushG
  split
  · rename_i t
    rw [wordProd_cons, wordProd_cons]
    simp only [Gen.eval]
    rw [← mul_assoc, x_mul_self, one_mul]
  · rename_i t
    simp only [wordProd_cons, Gen.eval]
    have : y * (y * (y * (y * (y * (y * wordProd t))))) = y ^ 6 * wordProd t := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, y_pow_six, one_mul]
  · rfl

theorem wordProd_normW (w : List Gen) : wordProd (normW w) = wordProd w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show wordProd (pushG g (normW w)) = _
    rw [wordProd_pushG, wordProd_cons, wordProd_cons, ih]

theorem wordProd_eq_inv_of_norm {u v : List Gen} (h : normW u = normW (invW v)) :
    wordProd u = (wordProd v)⁻¹ := by
  rw [← wordProd_invW, ← wordProd_normW u, h, wordProd_normW]

end CFSG.LeanEval.Ore.ThM
