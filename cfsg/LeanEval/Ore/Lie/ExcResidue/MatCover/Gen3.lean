module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF3

/-!
# Enumeration of the sorted key lists of total weight `n` with `∏ dK = 1`

Keys are bucketed by weight (`Bk.getD (w-1) []` = keys of weight `w`) so that the enumeration only
scans the keys of weight at most the remaining weight.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F3

/-- All keys `m * 16 + e` with `m ∈ irr` and `1 ≤ e ≤ n / deg m`. -/
@[expose] def keysN (irr : List ℕ) (n : ℕ) : List ℕ :=
  irr.flatMap fun m => (List.range' 1 (n / ((unpack3 m).length - 1))).map fun e => m * 16 + e

/-- Nondecreasing key lists of weight `n` (keys from the buckets `Bk`, all `≥ lo`). -/
@[expose] def genF (Bk : List (List ℕ)) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, lo =>
    if n = 0 then [[]] else
      (List.range' 1 (min n 8)).flatMap fun w =>
        (Bk.getD (w - 1) []).flatMap fun κ =>
          if lo ≤ κ then (genF Bk f (n - w) κ).map (κ :: ·) else []

@[expose] def gen (Bk : List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  (genF Bk n n 0).filter fun L => decide ((L.map dK).prod = 1)

lemma genF_complete (Bk : List (List ℕ)) (f : ℕ) :
    ∀ (L : List ℕ) (n lo : ℕ), n ≤ f →
    L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, x ∈ Bk.getD (wt x - 1) [] ∧ lo ≤ x ∧ 0 < wt x ∧ wt x ≤ 8) →
    (L.map wt).sum = n → L ∈ genF Bk f n lo := by
  induction f with
  | zero =>
    intro L n lo hn hp hL hs
    have hn0 : n = 0 := by omega
    subst hn0
    cases L with
    | nil => simp [genF]
    | cons x L =>
      have := (hL x (by simp)).2.2.1
      simp at hs; omega
  | succ f ih =>
    intro L n lo hn hp hL hs
    cases L with
    | nil =>
      simp at hs; subst hs; simp [genF]
    | cons κ L' =>
      have hκ := hL κ (by simp)
      have hs' : wt κ + (L'.map wt).sum = n := by simpa using hs
      have hn0 : n ≠ 0 := by omega
      have hle : wt κ ≤ n := by omega
      simp only [genF, hn0, if_false, List.mem_flatMap]
      refine ⟨wt κ, ?_, κ, hκ.1, ?_⟩
      · rw [List.mem_range'_1]; omega
      · rw [if_pos hκ.2.1]
        refine List.mem_map.mpr ⟨L', ih L' (n - wt κ) κ (by omega) (List.pairwise_cons.mp hp).2 ?_ (by omega), rfl⟩
        intro x hx
        have := hL x (List.mem_cons_of_mem _ hx)
        exact ⟨this.1, (List.pairwise_cons.mp hp).1 x hx, this.2.2⟩

lemma gen_complete (Bk : List (List ℕ)) (n : ℕ) (L : List ℕ) (hp : L.Pairwise (· ≤ ·))
    (hL : ∀ x ∈ L, x ∈ Bk.getD (wt x - 1) [] ∧ 0 < wt x ∧ wt x ≤ 8) (hs : (L.map wt).sum = n)
    (hd : (L.map dK).prod = 1) : L ∈ gen Bk n := by
  unfold gen
  rw [List.mem_filter]
  exact ⟨genF_complete Bk n L n 0 le_rfl hp
    (fun x hx => ⟨(hL x hx).1, Nat.zero_le _, (hL x hx).2⟩) hs, by simpa using hd⟩

end CFSG.LeanEval.Ore.ExcResidue.F3
