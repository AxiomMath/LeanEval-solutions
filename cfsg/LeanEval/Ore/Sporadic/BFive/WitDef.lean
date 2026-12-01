module

public import LeanEval.Ore.Sporadic.BFive.Wit

/-!
# Witness-table checker for the Sylow 5-subgroup of the Baby Monster

Boolean definitions (`witWord`, `witCheck`, `wChunkOK`) checking a table of triples `(c, k, zi)`,
one per element `y < 5^6` of the pc model, that `y = [k · n_c, zi]` for the coset word `n_c ∈ {1, n₀}`.
The table itself lives in `WitTab0`–`WitTab3`; `wChunkOK_spec` extracts a row from a verified chunk.
-/

public section

namespace CFSG.KC.BM.PcFive

/-- the two coset words: `[]` and `n₀` -/
@[expose] def witWord (c : ℕ) : List ℕ := bif c.beq 0 then [] else [0]

/-- Row check: `k · n_c(zi) = y · zi · k` in the pc model (so `y = [k n_c, zi]`). -/
@[expose] def witCheck (y c k zi : ℕ) : Bool :=
  (mulV (dec k) (wordA (witWord c) (dec zi))).beq (mulV (mulV (dec y) (dec zi)) (dec k))

/-- Check a chunk of witness rows starting at index `lo` (each coset code `c < 2` and each row valid). -/
@[expose] def wChunkOK : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | lo, (c, k, zi) :: t => Nat.blt c 2 && witCheck lo c k zi && wChunkOK (lo + 1) t

/-- A verified chunk gives a witness for every index it covers. -/
theorem wChunkOK_spec : ∀ (L : List (ℕ × ℕ × ℕ)) (lo : ℕ), wChunkOK lo L = true →
    ∀ i < L.length, ∃ c k zi, c < 2 ∧ witCheck (lo + i) c k zi = true
  | [], _, _, i, hi => absurd hi (by simp)
  | (c, k, zi) :: t, lo, h, 0, _ => by
    simp only [wChunkOK, Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨c, k, zi, h.1.1, h.1.2⟩
  | (c, k, zi) :: t, lo, h, i + 1, hi => by
    simp only [wChunkOK, Bool.and_eq_true] at h
    obtain ⟨c', k', z', hc, hw⟩ := wChunkOK_spec t (lo + 1) h.2 i (by simpa using hi)
    exact ⟨c', k', z', hc, by rwa [show lo + (i + 1) = lo + 1 + i by omega]⟩

end CFSG.KC.BM.PcFive
