module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits

/-!
# Enumeration of the sorted key lists of total weight `n`
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

/-- All keys `m * 16 + e` with `m ∈ irr` and `1 ≤ e ≤ n`. -/
@[expose] def keysN (irr : List ℕ) (n : ℕ) : List ℕ :=
  irr.flatMap fun m => (List.range' 1 n).map fun e => m * 16 + e

/-- Nondecreasing key lists of weight `n` (keys from `K`, all `≥ lo`). -/
@[expose] def genF (K : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, lo =>
    if n = 0 then [[]] else
      K.flatMap fun κ =>
        if lo ≤ κ ∧ 0 < wt κ ∧ wt κ ≤ n then (genF K f (n - wt κ) κ).map (κ :: ·) else []

@[expose] def gen (irr : List ℕ) (n : ℕ) : List (List ℕ) := genF (keysN irr n) n n 0

lemma genF_complete (K : List ℕ) (f : ℕ) : ∀ (L : List ℕ) (n lo : ℕ), n ≤ f →
    L.Pairwise (· ≤ ·) → (∀ x ∈ L, x ∈ K ∧ lo ≤ x ∧ 0 < wt x) → (L.map wt).sum = n →
    L ∈ genF K f n lo := by
  induction f with
  | zero =>
    intro L n lo hn hp hL hs
    have hn0 : n = 0 := by omega
    subst hn0
    cases L with
    | nil => simp [genF]
    | cons x L =>
      have := (hL x (by simp)).2.2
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
      refine ⟨κ, hκ.1, ?_⟩
      rw [if_pos ⟨hκ.2.1, hκ.2.2, hle⟩]
      refine List.mem_map.mpr ⟨L', ih L' (n - wt κ) κ (by omega) (List.pairwise_cons.mp hp).2 ?_ (by omega), rfl⟩
      intro x hx
      have := hL x (List.mem_cons_of_mem _ hx)
      exact ⟨this.1, (List.pairwise_cons.mp hp).1 x hx, this.2.2⟩

lemma gen_complete (irr : List ℕ) (n : ℕ) (L : List ℕ) (hp : L.Pairwise (· ≤ ·))
    (hL : ∀ x ∈ L, x ∈ keysN irr n ∧ 0 < wt x) (hs : (L.map wt).sum = n) : L ∈ gen irr n :=
  genF_complete _ n L n 0 le_rfl hp (fun x hx => ⟨(hL x hx).1, Nat.zero_le _, (hL x hx).2⟩) hs

end CFSG.LeanEval.Ore.ExcResidue
