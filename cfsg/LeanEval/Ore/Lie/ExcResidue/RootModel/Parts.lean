module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Glue

/-!
# Checking a table in pieces (certified executable model, WP3)

A long table (every column a long computation) is split into parts, each checked by its own
`decide +kernel`; `chkTab_of_parts` assembles them.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

variable {p : ℕ}

/-- The part `T` of a table starting at column `lo` agrees with `col`. -/
@[expose] def chkPart (lo : ℕ) (T : Tbl) (col : ℕ → SV p) : Bool :=
  (List.range T.length).all fun n =>
    decide (addSV (col (lo + n)) [] = (decCol (T.getD n []) : SV p))

@[expose] def chkParts (col : ℕ → SV p) : ℕ → List Tbl → Bool
  | _, [] => true
  | lo, T :: Ts => chkPart lo T col && chkParts col (lo + T.length) Ts

theorem chkParts_spec (col : ℕ → SV p) (Ts : List Tbl) :
    ∀ lo, chkParts col lo Ts = true → ∀ n < Ts.flatten.length,
      addSV (col (lo + n)) [] = (decCol (Ts.flatten.getD n []) : SV p) := by
  induction Ts with
  | nil => intro lo _ n hn; simp at hn
  | cons T Ts ih =>
    intro lo h n hn
    simp only [chkParts, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.flatten_cons] at hn ⊢
    by_cases hT : n < T.length
    · simp only [chkPart, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
      rw [List.getD_append _ _ _ _ hT]
      exact h1 n hT
    · have hn' : n - T.length < Ts.flatten.length := by
        simp only [List.length_append] at hn; omega
      have := ih (lo + T.length) h2 (n - T.length) hn'
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show lo + T.length + (n - T.length) = lo + n by omega] at this
      exact this

theorem chkTab_of_parts {N : ℕ} {Ts : List Tbl} {col : ℕ → SV p} (hN : Ts.flatten.length = N)
    (h : chkParts col 0 Ts = true) : chkTab N Ts.flatten col = true := by
  simp only [chkTab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hN, fun n hn => ?_⟩
  have := chkParts_spec col Ts 0 h n (by omega)
  simpa using this

end CFSG.LeanEval.Ore.ExcResidue.RM
