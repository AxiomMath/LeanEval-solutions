module

/-!
# `getD` on a tripled list (used by `kd_cert.py` in `pairlist` mode)
-/

public section

namespace CFSG.LeanEval.Ore.MWord

theorem getD_tri {α : Type} (l : List α) (d : α) (t x : Nat) (ht : t < l.length) (hx : x < 3) :
    (l ++ l ++ l).getD (t + l.length * x) d = l.getD t d := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases hx' with rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left ht]
  · rw [Nat.mul_one, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega)]
    have : t + l.length - l.length = t := by omega
    rw [this]
  · rw [List.getElem?_append_right (by simp; omega)]
    have : t + l.length * 2 - (l ++ l).length = t := by simp; omega
    rw [this]

end CFSG.LeanEval.Ore.MWord
