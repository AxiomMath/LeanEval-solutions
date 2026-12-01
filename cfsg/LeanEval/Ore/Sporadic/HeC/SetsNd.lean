module

public import LeanEval.Ore.Sporadic.HeC.SetsDefs

/-! Row-wise nodup criterion for `Fsets`, so that the quadratic check can be sharded over modules. -/

public section

namespace CFSG.LeanEval.Ore.HeC

/-- row `i` of the pairwise-distinctness check: entry `i` differs from all later entries -/
@[expose] def ndRow (l : List (List ℕ)) (i : ℕ) : Bool :=
  (l.drop (i + 1)).all fun s => s != l.getD i []

/-- shard `r` of `8`: all rows `i ≡ r (mod 8)` below 2058 -/
@[expose] def ndShard (r : ℕ) : Bool :=
  (List.range 2058).all fun i => i % 8 != r || ndRow Fsets i

theorem nodup_of_ndRow : ∀ l : List (List ℕ), (∀ i < l.length, ndRow l i = true) → l.Nodup
  | [] , _ => List.nodup_nil
  | a :: t, h => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_ndRow t fun i hi => ?_⟩
    · have := h 0 (by simp)
      simp only [ndRow, List.drop_succ_cons, List.drop_zero, List.all_eq_true, bne_iff_ne, ne_eq,
        List.getD_cons_zero] at this
      intro hm
      exact this a hm rfl
    · have := h (i + 1) (by simpa using hi)
      simpa [ndRow] using this

end CFSG.LeanEval.Ore.HeC
