module

/-!
# Distinctness of a function on `range n` by a bitset sweep (kernel friendly)
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.F5

/-- one sweep step -/
@[expose] def bitStep (f : Nat → Nat) (st : Bool × Nat) (k : Nat) : Bool × Nat :=
  (st.1 && !(st.2.testBit (f k)), st.2 ||| (1 <<< f k))

theorem bit_inv (f : Nat → Nat) : ∀ (l : List Nat) (st : Bool × Nat),
    (l.foldl (bitStep f) st).1 = true →
      st.1 = true ∧ (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) ∧ ∀ k ∈ l, st.2.testBit (f k) = false := by
  intro l
  induction l with
  | nil => intro st h; exact ⟨h, by simp, by simp⟩
  | cons k l ih =>
    intro st h
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih (bitStep f st k) h
    simp only [bitStep, Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨hst, hk⟩ := h1
    have hne : ∀ y ∈ l, f k ≠ f y := by
      intro y hy hfy
      have := h3 y hy
      simp only [bitStep, Nat.testBit_or, ← hfy, Nat.testBit_shiftLeft] at this
      simp at this
    refine ⟨hst, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases List.mem_cons.1 hx with hx1 | hx2
      · rcases List.mem_cons.1 hy with hy1 | hy2
        · rw [hx1, hy1]
        · subst hx1
          exact absurd hxy (hne y hy2)
      · rcases List.mem_cons.1 hy with hy1 | hy2
        · subst hy1
          exact absurd hxy.symm (hne x hx2)
        · exact h2 x hx2 y hy2 hxy
    · intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact hk
      · have := h3 k' hk'
        simp only [bitStep, Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem bit_inj (f : Nat → Nat) (n : Nat)
    (h : ((List.range n).foldl (bitStep f) (true, 0)).1 = true) :
    ∀ i < n, ∀ j < n, f i = f j → i = j := by
  intro i hi j hj hij
  exact (bit_inv f _ _ h).2.1 i (List.mem_range.2 hi) j (List.mem_range.2 hj) hij

end CFSG.LeanEval.Ore.LyR3.F5
