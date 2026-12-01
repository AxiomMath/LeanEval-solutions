module

public import LeanEval.Ore.Lie.G2.Three.Classes

public section

namespace CFSG.LeanEval.Ore.G2S

/-! ### Chunked transporter search (for pairs whose search tree is too big for one declaration) -/

@[expose] def chunkF (j k t : ℕ) : ℕ :=
  if (cfgK j k).condK 0 idC t = true then (cfgK j k).sub 2 1 (mc idC t) else 0

@[expose] def chunkSum (j k lo len : ℕ) : ℕ :=
  ((((cfgK j k).Ts 0).drop lo).take len |>.map (chunkF j k)).sum

theorem sum_drop_split (F : ℕ → ℕ) (L : List ℕ) (a b : ℕ) :
    ((L.drop a).map F).sum = (((L.drop a).take b).map F).sum + ((L.drop (a + b)).map F).sum := by
  conv_lhs => rw [← List.take_append_drop b (L.drop a)]
  have e : List.drop b (List.drop a L) = List.drop (a + b) L := by
    rw [List.drop_drop]
  rw [List.map_append, List.sum_append, e]

theorem sum_chunks (F : ℕ → ℕ) (L : List ℕ) (w : ℕ) : ∀ n : ℕ,
    (L.map F).sum = (∑ c ∈ Finset.range n, (((L.drop (w * c)).take w).map F).sum) +
      ((L.drop (w * n)).map F).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, sum_drop_split F L (w * n) w, Nat.mul_succ, add_assoc]

theorem pairOK_of_chunks (j k : ℕ) (h : ∀ c < 8, chunkSum j k (100 * c) 100 = 0)
    (hlen : ((cfgK j k).Ts 0).length ≤ 800) : pairOK j k = true := by
  unfold pairOK
  have h1 : (cfgK j k).sub 3 0 idC = 0 := by
    have e : (cfgK j k).sub 3 0 idC = ((((cfgK j k).Ts 0)).map (chunkF j k)).sum := rfl
    rw [e, sum_chunks (chunkF j k) _ 100 8]
    have h2 : ((((cfgK j k).Ts 0).drop (100 * 8)).map (chunkF j k)).sum = 0 := by
      rw [List.drop_of_length_le (by omega)]; simp
    rw [h2]
    have h3 : ∀ c ∈ Finset.range 8, ((((cfgK j k).Ts 0).drop (100 * c)).take 100 |>.map (chunkF j k)).sum = 0 :=
      fun c hc => h c (Finset.mem_range.1 hc)
    rw [Finset.sum_eq_zero h3]
  simp [h1]

end CFSG.LeanEval.Ore.G2S
