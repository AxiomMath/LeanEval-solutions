module

public import LeanEval.Ore.Sporadic.HS.Root

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

theorem rootCnt_chunks (prs : List (ℕ × ℕ)) (m : ℕ) :
    ∀ (n : ℕ) (l : List TE), l.length ≤ m * n →
      rootCnt prs l = ((List.range n).map fun i => rootCnt prs (chunkL l m i)).sum := by
  intro n
  induction n with
  | zero =>
    intro l h
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, rootCnt]
  | succ n ih =>
    intro l h
    have hsplit : rootCnt prs l = rootCnt prs (l.take (m * n)) + rootCnt prs (l.drop (m * n)) := by
      conv_lhs => rw [← List.take_append_drop (m * n) l]
      simp only [rootCnt, List.map_append, List.sum_append]
    have hlen : (l.take (m * n)).length ≤ m * n := by simp
    have hch : ∀ i < n, chunkL (l.take (m * n)) m i = chunkL l m i := by
      intro i hi
      simp only [chunkL, List.drop_take, List.take_take]
      congr 1
      have : m * i + m ≤ m * n := by nlinarith
      omega
    have hlast : chunkL l m n = l.drop (m * n) := by
      simp only [chunkL]
      apply List.take_of_length_le
      simp only [List.length_drop]
      have : m * (n + 1) = m * n + m := by ring
      omega
    rw [hsplit, ih _ hlen, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlast]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [hch i (List.mem_range.1 hi)]

end CFSG.LeanEval.Ore.HS
