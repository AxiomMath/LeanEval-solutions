module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.SignRefl

set_option maxSynthPendingDepth 3

@[expose] public section

namespace RamanujanPetersson

theorem sgOf_neg (a b c d : ℤ) : sgOf (-a) (-b) (-c) (-d) = (sgOf a b c d).neg := by
  unfold sgOf Sg.neg
  congr 1 <;> rw [← Int.sign_neg] <;> congr 1 <;> ring

def pzFunH (s : Sg) : ℚ := pzFunS s + pzFunS s.neg
def pzEH (s : Sg) : ℚ := pzES s + pzES s.neg
def pzHH (s : Sg) : ℚ := pzHS s + pzHS s.neg
def pzXH (s : Sg) : ℚ := pzXS s + pzXS s.neg
def pzYH (s : Sg) : ℚ := pzYS s + pzYS s.neg
def pzZH (s : Sg) : ℚ := pzZS s + pzZS s.neg

theorem neg_mk (a b c d : ℤ) : -(!![a, b; c, d] : Mat2) = !![-a, -b; -c, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pzFun_eq (a b c d : ℤ) : pzFun !![a, b; c, d] = pzFunS (sgOf a b c d) := by
  simp only [pzFun, pzFunS, pzT1_eq, pzT2_eq, pzT3_eq, pzT4_eq]

theorem pzHat_pzFun_mk (a b c d : ℤ) : pzHat pzFun !![a, b; c, d] = pzFunH (sgOf a b c d) := by
  simp only [pzHat, pzFunH, neg_mk, pzFun_eq, sgOf_neg]

theorem pzHat_pzE_mk (a b c d : ℤ) : pzHat pzE !![a, b; c, d] = pzEH (sgOf a b c d) := by
  simp only [pzHat, pzEH, neg_mk, pzE_eq, sgOf_neg]
theorem pzHat_pzH_mk (a b c d : ℤ) : pzHat pzH !![a, b; c, d] = pzHH (sgOf a b c d) := by
  simp only [pzHat, pzHH, neg_mk, pzH_eq, sgOf_neg]
theorem pzHat_pzX_mk (a b c d : ℤ) : pzHat pzX !![a, b; c, d] = pzXH (sgOf a b c d) := by
  simp only [pzHat, pzXH, neg_mk, pzX_eq, sgOf_neg]
theorem pzHat_pzY_mk (a b c d : ℤ) : pzHat pzY !![a, b; c, d] = pzYH (sgOf a b c d) := by
  simp only [pzHat, pzYH, neg_mk, pzY_eq, sgOf_neg]
theorem pzHat_pzZ_mk (a b c d : ℤ) : pzHat pzZ !![a, b; c, d] = pzZH (sgOf a b c d) := by
  simp only [pzHat, pzZH, neg_mk, pzZ_eq, sgOf_neg]

theorem mat_mk (N : Mat2) : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end RamanujanPetersson
