module

public import LeanEval.Ore.Sporadic.CertKitBig.SplitW

/-!
# Cheap contiguous-window cover check

`CertKitBig.coverOK cs len` costs `len * |cs|` kernel steps.  For windows that tile `[0, len)`
contiguously, `chainOK` checks the same fact with `|cs|` steps.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

/-- the windows `cs` tile `[pos, ∞)` contiguously from `pos` and reach at least `len`. -/
@[expose] def chainOK : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], pos, len => decide (len ≤ pos)
  | p :: cs, pos, len => (p.1 == pos) && chainOK cs (p.1 + p.2) len

theorem chainOK_cover : ∀ (cs : List (ℕ × ℕ)) (pos len : ℕ), chainOK cs pos len = true →
    ∀ k, pos ≤ k → k < len → ∃ p ∈ cs, p.1 ≤ k ∧ k < p.1 + p.2
  | [], pos, len, h, k, hk, hl => by
    simp only [chainOK, decide_eq_true_eq] at h; omega
  | p :: cs, pos, len, h, k, hk, hl => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hlt : k < p.1 + p.2
    · exact ⟨p, List.mem_cons_self, by omega, hlt⟩
    · obtain ⟨q, hq, hq'⟩ := chainOK_cover cs (p.1 + p.2) len h.2 k (by omega) hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- A contiguous tiling check implies `coverOK`. -/
theorem chain_cover {cs : List (ℕ × ℕ)} {len : ℕ} (h : chainOK cs 0 len = true) :
    coverOK cs len = true := by
  unfold coverOK
  rw [List.all_eq_true]
  intro k hk
  obtain ⟨p, hp, h1, h2⟩ := chainOK_cover cs 0 len h k (Nat.zero_le _) (List.mem_range.1 hk)
  exact List.any_eq_true.2 ⟨p, hp, by simp [h1, h2]⟩

end CFSG.LeanEval.Ore.CertKitBig
