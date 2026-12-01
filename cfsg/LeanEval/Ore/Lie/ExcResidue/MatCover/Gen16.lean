module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits16

/-!
# Enumeration of the sorted key lists of total weight `n` over `GF16`

Keys are paired with their (cheap) weight once, so the recursion only compares naturals.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- All keys `m * 16 + e` with `m ∈ irr` and `1 ≤ e ≤ n`. -/
@[expose] def keysN16 (irr : List ℕ) (n : ℕ) : List ℕ :=
  irr.flatMap fun m => (List.range' 1 n).map fun e => m * 16 + e

/-- The keys of each weight `1 .. n` (entry `w - 1` holds the keys of weight `w`). -/
@[expose] def keysW16 (irr : List ℕ) (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).map fun w => (keysN16 irr n).filter fun κ => wtc16 κ == w

/-- Nondecreasing key lists of weight `n` (keys from `KS`, all `≥ lo`). -/
@[expose] def genF16 (KS : List (List ℕ)) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, lo =>
    if n = 0 then [[]] else
      (List.range' 1 n).flatMap fun w => (KS.getD (w - 1) []).flatMap fun κ =>
        if lo ≤ κ then (genF16 KS f (n - w) κ).map (κ :: ·) else []

@[expose] def gen16 (irr : List ℕ) (n : ℕ) : List (List ℕ) := genF16 (keysW16 irr n) n n 0

lemma genF16_complete (KS : List (List ℕ)) (f : ℕ) : ∀ (L : List ℕ) (n lo : ℕ), n ≤ f →
    L.Pairwise (· ≤ ·) → (∀ x ∈ L, x ∈ KS.getD (wtc16 x - 1) [] ∧ lo ≤ x ∧ 0 < wtc16 x) →
    (L.map wtc16).sum = n → L ∈ genF16 KS f n lo := by
  induction f with
  | zero =>
    intro L n lo hn hp hL hs
    have hn0 : n = 0 := by omega
    subst hn0
    cases L with
    | nil => simp [genF16]
    | cons x L =>
      have := (hL x (by simp)).2.2
      simp at hs; omega
  | succ f ih =>
    intro L n lo hn hp hL hs
    cases L with
    | nil =>
      simp at hs; subst hs; simp [genF16]
    | cons κ L' =>
      have hκ := hL κ (by simp)
      have hs' : wtc16 κ + (L'.map wtc16).sum = n := by simpa using hs
      have hn0 : n ≠ 0 := by omega
      have hle : wtc16 κ ≤ n := by omega
      simp only [genF16, hn0, if_false, List.mem_flatMap, List.mem_range'_1]
      refine ⟨wtc16 κ, ⟨by omega, by omega⟩, κ, hκ.1, ?_⟩
      rw [if_pos hκ.2.1]
      refine List.mem_map.mpr ⟨L', ih L' (n - wtc16 κ) κ (by omega) (List.pairwise_cons.mp hp).2 ?_ (by omega), rfl⟩
      intro x hx
      have := hL x (List.mem_cons_of_mem _ hx)
      exact ⟨this.1, (List.pairwise_cons.mp hp).1 x hx, this.2.2⟩

lemma gen16_complete (irr : List ℕ) (n : ℕ) (L : List ℕ) (hp : L.Pairwise (· ≤ ·))
    (hL : ∀ x ∈ L, x ∈ keysN16 irr n ∧ 0 < wtc16 x) (hs : (L.map wtc16).sum = n) :
    L ∈ gen16 irr n := by
  refine genF16_complete _ n L n 0 le_rfl hp (fun x hx => ⟨?_, Nat.zero_le _, (hL x hx).2⟩) hs
  have hle : wtc16 x ≤ n := by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) (wtc16 x) (List.mem_map_of_mem hx)
    omega
  have hpos := (hL x hx).2
  have hw : wtc16 x - 1 < n := by omega
  unfold keysW16
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range']
  simp [(hL x hx).1, hw]
  all_goals first | omega | exact hw

end CFSG.LeanEval.Ore.ExcResidue
