module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkCount

/-!
# Fi24' count invariants: the invariance lemma
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem len_filter_bool (b : ℕ → Bool) :
    ((List.range 306936).filter b).length =
      ((Finset.range 306936).filter fun p => b p = true).card := by
  have := length_filter_range 306936 (fun p => b p = true)
  simpa using this

theorem getD_lt (Q : List ℕ) {k : ℕ} (hk : k < Q.length) : Q.getD k 0 ∈ Q := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem getD_map_app (f : ℕ → ℕ) (Q : List ℕ) {k : ℕ} (hk : k < Q.length) :
    (Q.map f).getD k 0 = f (Q.getD k 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
  simp

theorem typeCnt_map {y : P 306936} (hy : y ∈ GpR fi24T.π) {Q : List ℕ}
    (hQ : ∀ q ∈ Q, q < 306936) (pat : List ℕ) :
    typeCnt (Q.map (app y)) pat = typeCnt Q pat := by
  unfold typeCnt
  rw [List.length_map, len_filter_bool, len_filter_bool]
  symm
  refine Finset.card_bij (fun p _ => app y p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hp ⊢
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨app_lt y hp1, fun k hk => ?_⟩
    rw [getD_map_app _ Q hk, Fi24Tables.labC_inv fi24_checks y hy p _ hp1 (hQ _ (getD_lt Q hk))]
    exact hp2 k hk
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have := congrArg (app y⁻¹) hab
    rwa [app_inv_app, app_inv_app] at this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨app y⁻¹ b, ?_, app_app_inv y b⟩
    simp only [Finset.mem_filter, Finset.mem_range, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨app_lt _ hb1, fun k hk => ?_⟩
    have h1 := hb2 k hk
    rw [getD_map_app _ Q hk] at h1
    have h2 := Fi24Tables.labC_inv fi24_checks y hy (app y⁻¹ b) _ (app_lt _ hb1) (hQ _ (getD_lt Q hk))
    rw [app_app_inv] at h2
    rw [← h2]; exact h1

/-- **The invariance lemma.** A live candidate has the same count as the base point. -/
theorem not_live_of_typeCnt {τ : P 306936} (hτ : τ ∈ GpR fi24T.π) {ord i r : ℕ} (hi : i < 6)
    (hr : r < 306936) (pat : List ℕ)
    (hne : typeCnt (refPts τ ord i r) pat ≠ typeCnt (refPts τ ord i i) pat) :
    ¬ Live (GpR fi24T.π) τ i r := by
  rintro ⟨y, hy, hyr⟩
  rw [mem_Cset] at hy
  obtain ⟨hyG, hyc, hyfix⟩ := hy
  rw [refPts_map hyc hyfix hyr] at hne
  exact hne (typeCnt_map hyG (refPts_lt τ ord i i (by omega) (by omega)) pat)

end CFSG.LeanEval.Ore.Fi24S
