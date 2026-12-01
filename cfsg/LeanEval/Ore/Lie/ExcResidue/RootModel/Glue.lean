module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.LayerFpf

/-!
# From table checks to `TabSem` (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ}

theorem toVec_single_one (n : ℕ) :
    toVec τ ([(n, 1)] : SV p) = Finsupp.single (labelAt τ n) 1 := by
  simp [toVec_single]

/-- All indices of the table are below `N`. -/
@[expose] def validTbl (N : ℕ) (T : Tbl) : Bool :=
  T.all fun c => c.all fun e => decide (e.1 < N)

theorem TabSem.of_chk {N : ℕ} {T : Tbl} {f : Module.End (ZMod p) (RootModule τ (ZMod p))}
    {col : ℕ → SV p} (h : chkTab N T col = true) (hv : validTbl N T = true)
    (hcol : ∀ n < N, toVec τ (col n) = f (Finsupp.single (labelAt τ n) 1)) :
    TabSem τ p N T f := by
  have hl : T.length = N := by
    simp only [chkTab, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  refine ⟨hl, ?_, ?_⟩
  · intro c hc e he
    simp only [validTbl, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv c hc e he
  · intro n hn
    have := tabCol_spec (τ := τ) T col N h n
    have hT : T[n]? = some (T.getD n []) := by
      rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [tabCol, hT] at this
    rw [this]; exact hcol n hn

theorem TabSem.pinned (O : FOps τ p) {N : ℕ} {T : Tbl} (α : Fin τ.rank → ℤ)
    (d : Fin τ.rank × List ℕ × ℤ) (hd : pinnedData τ α = d)
    (h : chkTab N T (fun n => O.pinEd d [(n, 1)]) = true) (hv : validTbl N T = true) :
    TabSem τ p N T (pinnedE τ (ZMod p) α) :=
  TabSem.of_chk h hv fun n _ => by
    rw [← toVec_single_one, ← O.pinEd_apply α d hd]

theorem TabSem.word (O : FOps τ p) {N : ℕ} {T : Tbl} (w : List (Bool × ℕ))
    (h : chkTab N T (fun n => O.cApply w [(n, 1)]) = true) (hv : validTbl N T = true) :
    TabSem τ p N T (cUnit τ p w).val :=
  TabSem.of_chk h hv fun n _ => by
    rw [← toVec_single_one, O.cApply_apply]

theorem validTbl_getD {N : ℕ} {L : List Tbl} (h : L.all (validTbl N) = true) (i : ℕ) :
    validTbl N (L.getD i []) = true := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.all_eq_true.1 h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

/-- The codes list is exactly the roots whose `i0`-th coordinate is `d`. -/
@[expose] def layerOK (τ : Tag) (d : ℤ) (codes : List ℕ) (i0 : Fin τ.rank) : Bool :=
  (rcodes τ).all (fun c => ((decodeVec (τ := τ) c i0 == d) == codes.contains c)) &&
    codes.all (fun c => (rcodes τ).contains c)

theorem layer_hL {τ : Tag} (d : ℤ) (codes : List ℕ) (i0 : Fin τ.rank)
    (h : layerOK τ d codes i0 = true) (J : Set (Fin τ.rank))
    (hdeg : ∀ α, CFSG.LieType.Chevalley.parabolicDegree τ J α = α i0) (α : Fin τ.rank → ℤ) :
    (IsRoot τ α ∧ CFSG.LieType.Chevalley.parabolicDegree τ J α = d) ↔
      ∃ i < codes.length, α = decodeVec (τ := τ) (codes.getD i 0) := by
  simp only [layerOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [hdeg]
  constructor
  · rintro ⟨hr, hd⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((mem_rts_iff τ).2 hr)
    have := h1 c hc
    have hmem : c ∈ codes := by
      by_contra hn
      have : (decodeVec (τ := τ) c i0 == d) = false := by simpa [hn] using this
      simp [hd] at this
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hmem
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, hci]⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    have hm := List.getElem_mem hi
    have hr := (mem_rts_iff τ).1 (List.mem_map_of_mem (h2 _ hm))
    refine ⟨hr, ?_⟩
    have := h1 _ (h2 _ hm)
    simpa [hm] using this

end CFSG.LeanEval.Ore.ExcResidue.RM
