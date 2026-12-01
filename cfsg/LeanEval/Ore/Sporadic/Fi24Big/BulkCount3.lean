module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkCount2

/-!
# Fi24' count invariants: the kernel evaluator and the Boolean refutation test

`typeCntB hQ pat` is the popcount of the AND of the label rows `labRowBits (hQ k) (pat k)`; for point words
`hQ k` with `evW (hQ k) 0 = piF (Q k)` it equals the semantic count `typeCnt Q pat`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] noncomputable def andRows (hQ : List (List ℕ)) (pat : List ℕ) : ℕ :=
  ((List.range hQ.length).map fun k => labRowBits (hQ.getD k []) (pat.getD k 0)).foldl
    (· &&& ·) (2 ^ 306936 - 1)

@[expose] noncomputable def typeCntB (hQ : List (List ℕ)) (pat : List ℕ) : ℕ :=
  popBits (andRows hQ pat)

@[expose] noncomputable def histRefuted (hQr hQi : List (List ℕ)) (pat : List ℕ) : Bool :=
  typeCntB hQr pat != typeCntB hQi pat

theorem foldl_land_le (l : List ℕ) (V : ℕ) : l.foldl (· &&& ·) V ≤ V := by
  induction l generalizing V with
  | nil => exact le_rfl
  | cons a l ih => exact (ih _).trans (Nat.and_le_left)

theorem andRows_lt (hQ : List (List ℕ)) (pat : List ℕ) : andRows hQ pat < 2 ^ 306936 :=
  lt_of_le_of_lt (foldl_land_le _ _) (Nat.sub_lt (by positivity) (by norm_num))

theorem andRows_bit {hQ : List (List ℕ)} {pat : List ℕ}
    (hl : ∀ k < hQ.length, ∀ l ∈ hQ.getD k [], l < 26) {w : ℕ} (hw : w < 306936) :
    (andRows hQ pat).testBit w = ((List.range hQ.length).all fun k =>
      decide (labS w (evW (hQ.getD k []) 0) = pat.getD k 0)) := by
  unfold andRows
  rw [testBit_foldl_land, Nat.testBit_two_pow_sub_one, List.all_map]
  simp only [hw, decide_true, Bool.true_and]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
  constructor <;> intro h k hk
  · rw [← labRowBits_bit _ (hl k hk) _ hw]; exact h k hk
  · rw [labRowBits_bit _ (hl k hk) _ hw]; exact h k hk

theorem typeCntB_eq {hW : List (List ℕ)} {Q pat : List ℕ} (hlen : hW.length = Q.length)
    (hq : ∀ k < Q.length, (∀ l ∈ hW.getD k [], l < 26) ∧ evW (hW.getD k []) 0 = piF (Q.getD k 0))
    (hQlt : ∀ q ∈ Q, q < 306936) : typeCntB hW pat = typeCnt Q pat := by
  unfold typeCntB typeCnt
  rw [popBits_eq (andRows_lt hW pat), len_filter_bool, len_filter_bool]
  have hl : ∀ k < hW.length, ∀ l ∈ hW.getD k [], l < 26 := fun k hk => (hq k (hlen ▸ hk)).1
  refine Finset.card_bij (fun w _ => piF w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
    obtain ⟨hw1, hw2⟩ := hw
    rw [andRows_bit hl hw1, hlen] at hw2
    refine ⟨piF_lt hw1, ?_⟩
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hw2 ⊢
    intro k hk
    have h1 := hw2 k hk
    rw [(hq k hk).2] at h1
    rw [labC_piF (piF_lt hw1) (hQlt _ (getD_lt Q hk)), piF_invol]
    exact h1
  · intro a ha b hb hab
    have := congrArg piF hab
    rwa [piF_invol, piF_invol] at this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨piF p, ?_, piF_invol p⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨piF_lt hp1, ?_⟩
    rw [andRows_bit hl (piF_lt hp1), hlen]
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hp2 ⊢
    intro k hk
    rw [(hq k hk).2]
    have := hp2 k hk
    rw [labC_piF hp1 (hQlt _ (getD_lt Q hk))] at this
    exact this

/-- **Boolean refutation**: if the count invariant of `r` differs from that of the base point `i`,
`r` is not live. -/
theorem histRefuted_sound {τ : P 306936} (hτ : τ ∈ GpR fi24T.π) {ord i r : ℕ} (hi : i < 6)
    (hr : r < 306936) {hQr hQi : List (List ℕ)} {pat : List ℕ}
    (hlr : hQr.length = (refPts τ ord i r).length)
    (hqr : ∀ k < (refPts τ ord i r).length, (∀ l ∈ hQr.getD k [], l < 26) ∧
      evW (hQr.getD k []) 0 = piF ((refPts τ ord i r).getD k 0))
    (hli : hQi.length = (refPts τ ord i i).length)
    (hqi : ∀ k < (refPts τ ord i i).length, (∀ l ∈ hQi.getD k [], l < 26) ∧
      evW (hQi.getD k []) 0 = piF ((refPts τ ord i i).getD k 0))
    (h : histRefuted hQr hQi pat = true) : ¬ Live (GpR fi24T.π) τ i r := by
  apply not_live_of_typeCnt hτ hi hr pat
  unfold histRefuted at h
  simp only [bne_iff_ne, ne_eq] at h
  rw [typeCntB_eq hlr hqr (refPts_lt τ ord i r (by omega) hr),
    typeCntB_eq hli hqi (refPts_lt τ ord i i (by omega) (by omega))] at h
  exact h

end CFSG.LeanEval.Ore.Fi24S
