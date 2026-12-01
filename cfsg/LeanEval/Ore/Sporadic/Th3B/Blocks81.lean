module

public import LeanEval.Ore.Sporadic.Th3B.CGen
public import LeanEval.Ore.Sporadic.Th3B.Nc27Data

/-!
# Th, 3B: the 81 blocks of `X` (size 9) permuted by `c1, c2`

`bt p` is the block of the point `p`; `sg l` is the block permutation of the letter `l` (`0,1 = c1,c2`,
`2,3` their inverses).  Kernel checks: `bt (TL l p) = sg l (bt p)` for all 729 points, `sg l`, `sg (l+2)`
are mutually inverse permutations of `0..80`, and every block is hit.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Th3B

open CFSG.Sporadic.Th

@[expose] def bt (p : ℕ) : ℕ := BETA.getD p 0
@[expose] def sg (l b : ℕ) : ℕ := (SGT.getD l []).getD b 0
@[expose] def INV (l : ℕ) : ℕ := (l + 2) % 4

theorem blk_gen : ((List.range 4).all fun l => (List.range 729).all fun p =>
    Nat.beq (bt (TL l p)) (sg l (bt p))) = true := by decide +kernel

theorem sg_perm : ((List.range 4).all fun l => (List.range 81).all fun b =>
    Nat.blt (sg l b) 81 && Nat.beq (sg (INV l) (sg l b)) b) = true := by decide +kernel

theorem bt_lt : ((List.range 729).all fun p => Nat.blt (bt p) 81) = true := by decide +kernel

theorem bt_surj : ((List.range 81).all fun b => (List.range 729).any fun p => Nat.beq (bt p) b) = true := by
  decide +kernel

theorem TL_lt : ((List.range 4).all fun l => (List.range 729).all fun p => Nat.blt (TL l p) 729) = true := by
  decide +kernel

theorem blk_gen' {l p : ℕ} (hl : l < 4) (hp : p < 729) : bt (TL l p) = sg l (bt p) := by
  have h1 := List.all_eq_true.1 blk_gen l (List.mem_range.2 hl)
  have h2 := List.all_eq_true.1 h1 p (List.mem_range.2 hp)
  exact Nat.eq_of_beq_eq_true h2

theorem sg_lt {l b : ℕ} (hl : l < 4) (hb : b < 81) : sg l b < 81 := by
  have h1 := List.all_eq_true.1 sg_perm l (List.mem_range.2 hl)
  have h2 := List.all_eq_true.1 h1 b (List.mem_range.2 hb)
  simp only [Bool.and_eq_true, Nat.blt_eq] at h2
  exact h2.1

theorem sg_inv {l b : ℕ} (hl : l < 4) (hb : b < 81) : sg (INV l) (sg l b) = b := by
  have h1 := List.all_eq_true.1 sg_perm l (List.mem_range.2 hl)
  have h2 := List.all_eq_true.1 h1 b (List.mem_range.2 hb)
  simp only [Bool.and_eq_true, Nat.blt_eq] at h2
  exact Nat.eq_of_beq_eq_true h2.2

theorem bt_lt' {p : ℕ} (hp : p < 729) : bt p < 81 := by
  have h := List.all_eq_true.1 bt_lt p (List.mem_range.2 hp)
  simpa using h

theorem bt_surj' {b : ℕ} (hb : b < 81) : ∃ p < 729, bt p = b := by
  have h := List.any_eq_true.1 (List.all_eq_true.1 bt_surj b (List.mem_range.2 hb))
  obtain ⟨p, hp, hpb⟩ := h
  exact ⟨p, List.mem_range.1 hp, Nat.eq_of_beq_eq_true hpb⟩

theorem TL_lt' {l p : ℕ} (hl : l < 4) (hp : p < 729) : TL l p < 729 := by
  have h1 := List.all_eq_true.1 TL_lt l (List.mem_range.2 hl)
  have h2 := List.all_eq_true.1 h1 p (List.mem_range.2 hp)
  simpa using h2

end CFSG.LeanEval.Ore.Th3B
