module

public import LeanEval.Ore.Sporadic.CertKitBig.Split

/-!
# CertKitBig: weighted (variable-size) chunk covers

`all_of_cover`: a list is checked by a list `cs` of `(start, len)` windows that together cover it.
Used when the cost of candidates is very uneven (a few survivors have large subtrees): the generator
balances the windows by the expected search-node count.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ} {X : Type}

/-- every index `< len` lies in some window -/
@[expose] def coverOK (cs : List (ℕ × ℕ)) (len : ℕ) : Bool :=
  (List.range len).all fun k => cs.any fun p => decide (p.1 ≤ k) && decide (k < p.1 + p.2)

/-- A list satisfies `f` everywhere if each window of a covering family of windows does. -/
theorem all_of_cover {α : Type*} (l : List α) (f : α → Bool) (cs : List (ℕ × ℕ))
    (hcov : coverOK cs l.length = true)
    (h : ∀ p ∈ cs, ((l.drop p.1).take p.2).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  unfold coverOK at hcov
  have := List.all_eq_true.1 hcov k (List.mem_range.2 hk)
  obtain ⟨p, hp, hp2⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
  have hj := List.all_eq_true.1 (h p hp)
  apply hj
  rw [List.mem_iff_getElem]
  refine ⟨k - p.1, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega


/-- windows form a contiguous chain starting at `acc` and reaching `len` -/
@[expose] def contigGo (len : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | acc, [] => decide (len ≤ acc)
  | acc, p :: r => (p.1 == acc) && contigGo len (acc + p.2) r

/-- Soundness of the contiguous-cover check: every index in `[acc, len)` lies in a window. -/
theorem contigGo_spec (len : ℕ) : ∀ (cs : List (ℕ × ℕ)) (acc : ℕ), contigGo len acc cs = true →
    ∀ k, acc ≤ k → k < len → ∃ p ∈ cs, p.1 ≤ k ∧ k < p.1 + p.2
  | [], acc, h, k, hk, hl => by
      simp only [contigGo, decide_eq_true_eq] at h; omega
  | p :: r, acc, h, k, hk, hl => by
      simp only [contigGo, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hkp : k < acc + p.2
      · exact ⟨p, List.mem_cons_self .., by omega, by omega⟩
      · obtain ⟨q, hq, hq2⟩ := contigGo_spec len r (acc + p.2) h2 k (by omega) hl
        exact ⟨q, List.mem_cons_of_mem _ hq, hq2⟩

/-- A contiguous list of windows covers `[0, len)`. -/
theorem coverOK_of_contig (cs : List (ℕ × ℕ)) (len : ℕ) (h : contigGo len 0 cs = true) :
    coverOK cs len = true := by
  unfold coverOK
  rw [List.all_eq_true]
  intro k hk
  obtain ⟨p, hp, h1, h2⟩ := contigGo_spec len cs 0 h k (Nat.zero_le _) (List.mem_range.1 hk)
  exact List.any_eq_true.2 ⟨p, hp, by simp [h1, h2]⟩

/-- Window checks of `clsT` covering all level-`i` candidates give the branch-pruning hypothesis of the centraliser bound. -/
theorem Cfg.hcls_of_cover (c : Cfg n m X) (A : ℕ → List ℕ) (i : ℕ) (cs : List (ℕ × ℕ))
    (hcov : coverOK cs (c.Ts i c.E.idC).length = true)
    (h : ∀ p ∈ cs, (((c.Ts i c.E.idC).drop p.1).take p.2).all (c.clsT A i) = true) :
    ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 := by
  intro t ht
  have := List.all_eq_true.1 (all_of_cover _ _ cs hcov h) t ht
  exact c.clsT_spec A i t this

end CFSG.LeanEval.Ore.CertKitBig
