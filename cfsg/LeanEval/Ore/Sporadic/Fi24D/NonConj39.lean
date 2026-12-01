module

public import LeanEval.Ore.Sporadic.Fi24D.NonConjFusion
public import LeanEval.Ore.Sporadic.Fi24D.Orders
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp

/-!
# Fi24-D: `39a ≁ 39b`

`C(39a)` has order `117 = 39·3` and contains an element outside `⟨39a⟩`; this lower bound `78`
beats the fusion double-count bound `58.5` that would hold if `39a ~ 39b`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Non-conjugacy by a fusion class-sum bound: if the fusion lists of `i` and `j` are disjoint and the centraliser of `rep i` has order at least `L`, large enough to violate the class-count inequality, then `rep i` and `rep j` are not conjugate. -/
theorem nonconj_of_fusion_sum_L (i j : Fin 108) (hd : ∀ x ∈ fusT i, x ∉ fusT j) (L : ℕ)
    (hL : L ≤ Nat.card (Subgroup.centralizer {rep i}))
    (hlt : fixT i * N23 < L *
      (∑ a : Fin (fusT i).length, N23 / fi23CentT (fusIdx i a) +
       ∑ b : Fin (fusT j).length, N23 / fi23CentT (fusIdx j b))) :
    ¬ IsConj (rep i) (rep j) := by
  refine not_isConj_of_fusion_sum_L (K := M) (rep i) (rep j)
    (fun a : Fin (fusT i).length => fi23EquivM.symm (fi23R (fusIdx i a)))
    (fun b : Fin (fusT j).length => fi23EquivM.symm (fi23R (fusIdx j b)))
    (fun a => fi23CentT (fusIdx i a)) (fun b => fi23CentT (fusIdx j b))
    (fusion_hk i) (fusion_hk j) ?_ ?_ (root : Fin 306936) stabilizer_eq_M (fixT i)
    (le_of_eq (fixc i)) L hL ?_
  · rintro (a | a) (b | b) hab hconj
    · exact fi23R_nonconj _ _ (fun h => hab (congrArg Sum.inl (fusIdx_injective i h)))
        ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fusIdx_ne_of_disjoint i j hd a b) ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fun h => fusIdx_ne_of_disjoint i j hd b a h.symm)
        ((isConj_M_iff _ _).1 hconj)
    · exact fi23R_nonconj _ _ (fun h => hab (congrArg Sum.inr (fusIdx_injective j h)))
        ((isConj_M_iff _ _).1 hconj)
  · rintro (a | a)
    · simp only [Sum.elim_inl]; rw [card_centralizer_M]; exact fi23R_cent _
    · simp only [Sum.elim_inr]; rw [card_centralizer_M]; exact fi23R_cent _
  · rw [card_M']; exact hlt

/-- Two words in the 26 letters differing on some chain base point represent different elements of `J`. -/
theorem ne_of_ev {x y : List ℕ} (hx : ∀ l ∈ x, l < 26) (hy : ∀ l ∈ y, l < 26)
    (h : ∃ t < 6, evS x.reverse cb[t]! ≠ evS y.reverse cb[t]!) : wordElt x ≠ wordElt y := by
  intro he
  obtain ⟨t, ht, hne⟩ := h
  apply hne
  have hlt : ∀ t < 6, cb[t]! < 306936 := by decide
  have h1 := idx_wordElt_ev x hx _ (hlt t ht)
  have h2 := idx_wordElt_ev y hy _ (hlt t ht)
  rw [he] at h1
  rw [evS_reverse x hx _ (hlt t ht), evS_reverse y hy _ (hlt t ht), ← h1, ← h2]

/-- The element of the word `w` repeated `m` times is the `m`-th power of the element of `w`. -/
theorem wordElt_replicate (w : List ℕ) : ∀ m : ℕ,
    wordElt (List.replicate m w).flatten = wordElt w ^ m
  | 0 => by simp [wordElt_nil]
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, wordElt_append, wordElt_replicate w m, pow_succ']

/-- an element commuting with `rep 98`, outside `⟨rep 98⟩` -/
@[expose] def h39 : List ℕ :=
  [0, 25, 16, 14, 0, 4, 6, 19, 24, 6, 8, 23, 17, 14, 8, 11, 12, 14, 20, 17, 23, 15, 15, 23, 24, 17, 24]

/-- The word `h39` uses only the 26 letters. -/
theorem h39_lt : ∀ l ∈ h39, l < 26 := by decide +kernel

/-- The element of `h39` commutes with `rep 98`. -/
theorem h39_comm : Commute (wordElt h39) (rep 98) := by
  unfold Commute SemiconjBy rep
  rw [← wordElt_append, ← wordElt_append]
  refine eq_of_ev ?_ ?_ ?_
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact h39_lt l hl
    · exact word_lt 98 l hl
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact word_lt 98 l hl
    · exact h39_lt l hl
  · decide +kernel

/-- Boolean check that, for each `m < 39`, `h39` and the `m`-fold repetition of the word of class 98 differ at some chain base point. -/
@[expose] noncomputable def h39Chk : Bool :=
  (List.range 39).all fun m => (List.range 6).any fun t =>
    evS h39.reverse cb[t]! != evS (List.replicate m (word 98)).flatten.reverse cb[t]!

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- The check `h39Chk` succeeds. -/
theorem h39Chk_true : h39Chk = true := by decide +kernel

/-- For each `m < 39`, some chain base point distinguishes `h39` from the `m`-fold repetition of the word of class 98. -/
theorem h39_ev : ∀ m < 39, ∃ t < 6,
    evS h39.reverse cb[t]! ≠ evS (List.replicate m (word 98)).flatten.reverse cb[t]! := by
  intro m hm
  have h := h39Chk_true
  unfold h39Chk at h
  rw [List.all_eq_true] at h
  have h2 := h m (List.mem_range.2 hm)
  rw [List.any_eq_true] at h2
  obtain ⟨t, ht, hne⟩ := h2
  exact ⟨t, List.mem_range.1 ht, by simpa using hne⟩

/-- The element of `h39` is not a power `rep 98 ^ m` with `m < 39`. -/
theorem h39_notin : ∀ m < 39, wordElt h39 ≠ rep 98 ^ m := by
  intro m hm
  have : rep 98 ^ m = wordElt (List.replicate m (word 98)).flatten := by
    rw [wordElt_replicate]; rfl
  rw [this]
  have hall : ∀ l ∈ (List.replicate m (word 98)).flatten, l < 26 := by
    intro l hl
    obtain ⟨u, hu, hlu⟩ := List.mem_flatten.1 hl
    rw [(List.eq_of_mem_replicate hu)] at hlu
    exact word_lt 98 l hlu
  exact ne_of_ev h39_lt hall (h39_ev m hm)

/-- The centraliser of `rep 98` has order at least `78`. -/
theorem card_cent_98 : 78 ≤ Nat.card (Subgroup.centralizer {rep 98}) := by
  have h := two_mul_le_card_centralizer (rep 98) (wordElt h39) h39_comm (by
    rw [rep_orderOf]; exact h39_notin)
  rw [rep_orderOf] at h
  have : ordT 98 = 39 := by decide +kernel
  omega

/-- The class representatives `rep 98` and `rep 99` are not conjugate in `J`. -/
theorem nonconj_98_99 : ¬ IsConj (rep 98) (rep 99) :=
  nonconj_of_fusion_sum_L 98 99 (by decide +kernel) 78 card_cent_98 (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24D
