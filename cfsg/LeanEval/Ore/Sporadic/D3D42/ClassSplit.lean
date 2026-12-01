module

public import LeanEval.Ore.Sporadic.CertKit.Data

public section

namespace CFSG.LeanEval.Ore.CertKit

theorem all_of_chunks {α : Type*} (l : List α) (f : α → Bool) (s : ℕ) (hs : 0 < s)
    (h : ∀ j, ((l.drop (s * j)).take s).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hx
  have hj := List.all_eq_true.1 (h (n / s))
  apply hj
  rw [List.mem_iff_getElem]
  have h1 : s * (n / s) ≤ n := Nat.mul_div_le n s
  have h2 : n < s * (n / s) + s := by
    have := Nat.lt_mul_div_succ n hs
    rw [Nat.mul_succ] at this; omega
  refine ⟨n - s * (n / s), ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

namespace CertData

variable (D : CertData)

/-- The inner test of `classOK` at level `i` for the transversal `t`. -/
@[expose] def classT (k i t : ℕ) : Bool :=
  (D.Ai k i).contains (D.E.dg t i) || !((D.cfgK k k).condK i (D.E.idC) t) ||
    ((D.cfgK k k).sub (D.m - 1 - i) (i + 1) t == 0)

theorem classOK_of_chunks (k : ℕ) (s : ℕ → ℕ) (hs : ∀ i, 0 < s i)
    (h : ∀ i, i < D.m → ∀ j, ((((D.cfgK k k).Ts i).drop (s i * j)).take (s i)).all (D.classT k i) = true) :
    D.classOK k = true := by
  unfold classOK
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  exact all_of_chunks _ _ (s i) (hs i) (h i hi)

end CertData

end CFSG.LeanEval.Ore.CertKit
