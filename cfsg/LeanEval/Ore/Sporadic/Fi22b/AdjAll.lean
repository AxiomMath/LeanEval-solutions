module

public import LeanEval.Ore.Sporadic.Fi22b.ChainLabels
public import LeanEval.Ore.Sporadic.Fi22b.AdjS0
public import LeanEval.Ore.Sporadic.Fi22b.AdjS1
public import LeanEval.Ore.Sporadic.Fi22b.AdjS2
public import LeanEval.Ore.Sporadic.Fi22b.AdjS3
public import LeanEval.Ore.Sporadic.Fi22b.AdjS4
public import LeanEval.Ore.Sporadic.Fi22b.AdjS5
public import LeanEval.Ore.Sporadic.Fi22b.AdjS6
public import LeanEval.Ore.Sporadic.Fi22b.AdjS7
public import LeanEval.Ore.Sporadic.Fi22b.AdjS8
public import LeanEval.Ore.Sporadic.Fi22b.AdjS9
public import LeanEval.Ore.Sporadic.Fi22b.AdjS10
public import LeanEval.Ore.Sporadic.Fi22b.AdjS11

/-!
# `Fi22`: adjacency rows, all shards

Combines the twelve kernel-checked shards `adjShard_0 … adjShard_11` (300 rows each, the last one
210) into `adjRowOK_all`: the adjacency-row certificate holds for every point `p < 3510` of the
permutation model of `Fi22`.  Route: kernel-checked certificate (`decide +kernel`) on data.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

/-- A passing shard certifies each of its rows. -/
theorem shard_row {lo n d : ℕ} (h : adjShard lo n = true) (hd : d < n) :
    adjRowOK (lo + d) = true := by
  unfold adjShard at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact h d hd

/-- The adjacency-row certificate holds for every one of the 3510 points. -/
theorem adjRowOK_all (p : ℕ) (hp : p < 3510) : adjRowOK p = true := by
  have hs : p / 300 < 12 := by omega
  have hd : p % 300 < 300 := Nat.mod_lt p (by norm_num)
  have e : p = 300 * (p / 300) + p % 300 := (Nat.div_add_mod p 300).symm
  rw [e]
  generalize p / 300 = s at *
  generalize p % 300 = d at *
  have hd' : s = 11 → d < 210 := by
    intro h; subst h; omega
  interval_cases s
  · simpa using shard_row (lo := 0) (n := 300) (d := d) adjShard_0 (by omega)
  · simpa using shard_row (lo := 300) (n := 300) (d := d) adjShard_1 (by omega)
  · simpa using shard_row (lo := 600) (n := 300) (d := d) adjShard_2 (by omega)
  · simpa using shard_row (lo := 900) (n := 300) (d := d) adjShard_3 (by omega)
  · simpa using shard_row (lo := 1200) (n := 300) (d := d) adjShard_4 (by omega)
  · simpa using shard_row (lo := 1500) (n := 300) (d := d) adjShard_5 (by omega)
  · simpa using shard_row (lo := 1800) (n := 300) (d := d) adjShard_6 (by omega)
  · simpa using shard_row (lo := 2100) (n := 300) (d := d) adjShard_7 (by omega)
  · simpa using shard_row (lo := 2400) (n := 300) (d := d) adjShard_8 (by omega)
  · simpa using shard_row (lo := 2700) (n := 300) (d := d) adjShard_9 (by omega)
  · simpa using shard_row (lo := 3000) (n := 300) (d := d) adjShard_10 (by omega)
  · simpa using shard_row (lo := 3300) (n := 210) (d := d) adjShard_11 (by omega)

end CFSG.LeanEval.Ore.Fi22S
