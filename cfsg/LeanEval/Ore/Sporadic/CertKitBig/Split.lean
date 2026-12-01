module

public import LeanEval.Ore.Sporadic.CertKitBig.Defs

/-!
# CertKitBig: splitting kernel checks into chunks

`hcls` and `hpair` of `ore_of_big_classes(_nc)` are `∀ t ∈ Ts i x, …` statements over a candidate list
(31671 candidates at level 0 for Fi23).  A single `decide +kernel` over the whole list is too slow
and too memory hungry (the kernel does not share), so the generator emits one small theorem per
chunk `((l.drop (s*j)).take s)` and the lemmas below assemble them.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ} {X : Type}

/-- A list satisfies `f` everywhere if each chunk of length `s` does (used to split kernel checks into shards). -/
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

/-- chunks beyond the end of the list are empty -/
theorem chunk_nil {α : Type*} (l : List α) (s c : ℕ) (h : l.length ≤ s * c) :
    (l.drop (s * c)).take s = [] := by
  simp [List.drop_eq_nil_of_le h]

variable (c : Cfg n m X)

/-- the test of `hcls` at level `i` for the candidate `t` (root node `x`). -/
@[expose] def Cfg.clsT (A : ℕ → List ℕ) (i : ℕ) (t : X) : Bool :=
  decide (c.E.dg t i ∈ A i) || !(c.condK i c.E.idC t) || (c.sub (m - 1 - i) (i + 1) t == 0)

/-- The class test `clsT` implies the branch-pruning condition for the candidate `t`. -/
theorem Cfg.clsT_spec (A : ℕ → List ℕ) (i : ℕ) (t : X) (h : c.clsT A i t = true) :
    c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0 := by
  unfold Cfg.clsT at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  tauto

/-- `hcls` at level `i` from chunk checks (`s` = chunk size). -/
theorem Cfg.hcls_of_chunks (A : ℕ → List ℕ) (i s : ℕ) (hs : 0 < s)
    (h : ∀ j, (((c.Ts i c.E.idC).drop (s * j)).take s).all (c.clsT A i) = true) :
    ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 := by
  intro t ht
  have := List.all_eq_true.1 (all_of_chunks _ _ s hs h) t ht
  exact c.clsT_spec A i t this

/-- the summand of `sub (r+1) i x` for the candidate `t`. -/
@[expose] def Cfg.subT (r i : ℕ) (x t : X) : ℕ :=
  if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0

/-- `sub (r+1) i x = 0` from chunk checks over the candidates of `x`. -/
theorem Cfg.sub_zero_of_chunks (r i : ℕ) (x : X) (s : ℕ) (hs : 0 < s)
    (h : ∀ j, (((c.Ts i x).drop (s * j)).take s).all (fun t => c.subT r i x t == 0) = true) :
    c.sub (r + 1) i x = 0 := by
  have h0 := List.all_eq_true.1 (all_of_chunks _ _ s hs h)
  show ((c.Ts i x).map fun t => if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0).sum = 0
  rw [List.sum_eq_zero_iff]
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  simpa [Cfg.subT] using h0 t ht

end CFSG.LeanEval.Ore.CertKitBig
