module

public import LeanEval.Ore.Sporadic.J4.P5.X5Bool

/-!
# `J4-P`, `p = 5`: group-theoretic consequences of the Boolean checks
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2A Subgroup

/-- the element of `J` given by a word in the nine letters -/
@[expose] noncomputable def el (u : List Int) : J := wordProd Y u

@[expose, reducible] noncomputable def tt : J := el [1]

theorem el_append (u v : List Int) : el (u ++ v) = el u * el v := wordProd_append Y u v

theorem el_nil : el [] = 1 := rfl

theorem el_eq_of_beqW {u v : List Int} (h : beqW u v = true) : el u = el v := wy_eq_of_beq h

theorem el_ne_of_beqW {u v : List Int} (h : (beqW u v == false) = true) : el u ≠ el v :=
  wy_ne_of_beq h

theorem el_pw (k : ℕ) (w : List Int) : el (pw k w) = el w ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : pw (k + 1) w = w ++ pw k w := by simp [pw, List.replicate_succ]
    rw [this, el_append, ih, pow_succ']

theorem el_inv {w : List Int} (h : ∀ l ∈ w, l ≠ 0) : el (invW w) = (el w)⁻¹ :=
  wordProd_invWord Y w h

theorem ok_ne {w : List Int} (h : okWord w = true) : ∀ l ∈ w, l ≠ 0 := by
  intro l hl h0
  have := List.all_eq_true.1 h l hl
  simp [okLetter, h0] at this

theorem ok_gw {L : List (List Int)} (h : L.all okWord = true) (i : ℕ) : okWord (gw L i) = true := by
  unfold gw
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact List.all_eq_true.1 h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

theorem ok_append {u v : List Int} (hu : okWord u = true) (hv : okWord v = true) :
    okWord (u ++ v) = true := by
  unfold okWord at *
  rw [List.all_append, hu, hv]; rfl

theorem ok_inv {w : List Int} (h : okWord w = true) : okWord (invW w) = true := by
  unfold invW okWord at *
  rw [List.all_eq_true] at *
  intro l hl
  simp only [List.mem_map, List.mem_reverse] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  have := h l' hl'
  simpa [okLetter] using this

/-- the centralizer of `tt` -/
noncomputable abbrev CC : Subgroup J := centralizer ({tt} : Set J)

theorem Y_mem (m : ℕ) (hm : m < 8) : Y m ∈ CC := by
  have h := chkCent_true
  unfold chkCent at h
  have := List.all_eq_true.1 h m (List.mem_range.2 hm)
  have e := el_eq_of_beqW this
  rw [el_append, el_append] at e
  rw [mem_centralizer_singleton_iff]
  have e1 : el [(m : Int) + 1] = Y m := by
    simp [el, wordProd]
  have e0 : tt = el [1] := rfl
  rw [e1] at e
  rw [e0]
  exact e.symm

theorem el_letter_mem {l : Int} (h : okLetter l = true) : el [l] ∈ CC := by
  simp only [okLetter, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : el [l] = if 0 < l then Y (l.toNat - 1) else (Y ((-l).toNat - 1))⁻¹ := by
    simp [el, wordProd]
  rw [e]
  split_ifs with h0
  · exact Y_mem _ (by omega)
  · exact inv_mem (Y_mem _ (by omega))

theorem el_mem_C : ∀ w : List Int, okWord w = true → el w ∈ CC
  | [], _ => one_mem _
  | l :: w, h => by
    have h' : okLetter l = true ∧ okWord w = true := by
      simpa [okWord] using h
    have e : el (l :: w) = el [l] * el w := el_append [l] w
    rw [e]
    exact mul_mem (el_letter_mem h'.1) (el_mem_C w h'.2)

end CFSG.LeanEval.Ore.J4P5
