module

public import LeanEval.Ore.Sporadic.CertKitFast.Data

/-!
# CertKitFast: chunked `classOK` (for classes whose search is too long for one file)
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

namespace CertData
variable (D : CertData)

/-- The `classOK` condition for one transversal `t` of level `i`. -/
@[expose] def classPt (k i : ℕ) (t : ℕ) : Bool :=
  (D.Ai k i).contains (D.E.dg t i) || !((D.cfgK k k).condK i (D.E.idC) t) ||
    ((D.cfgK k k).sub (D.m - 1 - i) (i + 1) t == 0)

/-- `classOK` restricted to the transversals `lo ≤ index < lo + len` of level `i`. -/
@[expose] def classChunk (k i lo len : ℕ) : Bool :=
  (((D.cfgK k k).Ts i).drop lo |>.take len).all (D.classPt k i)

theorem classOK_eq (k : ℕ) :
    D.classOK k = (List.range D.m).all fun i => ((D.cfgK k k).Ts i).all (D.classPt k i) := rfl

theorem all_of_chunks {α : Type*} (l : List α) (f : α → Bool) (S N : ℕ) (hl : l.length ≤ N * S)
    (hS : 0 < S) (h : ∀ c < N, ((l.drop (c * S)).take S).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hc : i / S < N := by
    rw [Nat.div_lt_iff_lt_mul hS]; exact lt_of_lt_of_le hi hl
  have := List.all_eq_true.1 (h (i / S) hc)
  apply this
  rw [List.mem_iff_getElem]
  refine ⟨i % S, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    have : i % S < S := Nat.mod_lt _ hS
    have h2 := Nat.div_add_mod' i S
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    have h2 := Nat.div_add_mod' i S
    omega

theorem classOK_of_chunks (k : ℕ) (S : ℕ) (hS : 0 < S) (N : ℕ → ℕ)
    (hl : ∀ i < D.m, ((D.cfgK k k).Ts i).length ≤ N i * S)
    (h : ∀ i < D.m, ∀ c < N i, D.classChunk k i (c * S) S = true) : D.classOK k = true := by
  rw [classOK_eq]
  rw [List.all_eq_true]
  intro i hi
  exact all_of_chunks _ _ S (N i) (hl i (List.mem_range.1 hi)) hS (h i (List.mem_range.1 hi))

end CertData

end CFSG.LeanEval.Ore.CertKitFast
