module

public import LeanEval.Ore.Sporadic.J4.P5.X5Facts

/-!
# `J4-P`, `p = 5`: the Sylow `2`-subgroup `S` of `C(t)` of order `64`
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2A Subgroup

theorem letters_ok : eW.all okWord = true ∧ cjW.all okWord = true ∧ sgW.all okWord = true ∧
    repsW.all okWord = true ∧ okWord x7W = true ∧ okWord mW = true ∧ csW.all okWord = true := by
  have h := chkLetters_true
  simp only [chkLetters, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

@[expose] noncomputable def eE (l : ℕ) : J := el (gw eW l)

@[expose] noncomputable def slE (k : ℕ) : J := el (gw slW k)

@[expose] noncomputable def gS : Set J := {slE 0, slE 1, slE 2}

@[expose] noncomputable def SS : Subgroup J := closure gS

theorem Ttab_lt : ∀ l k, l < 64 → k < 6 → (Ttab.getD l []).getD k 0 < 64 := by
  have h : (List.range 64).all (fun l => (List.range 6).all fun k =>
      decide ((Ttab.getD l []).getD k 0 < 64)) = true := by decide +kernel
  intro l k hl hk
  exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h l (List.mem_range.2 hl)) k
    (List.mem_range.2 hk))

theorem tab_eq {l k : ℕ} (hl : l < 64) (hk : k < 6) :
    eE l * slE k = eE ((Ttab.getD l []).getD k 0) := by
  have h := chkTab_true
  unfold chkTab at h
  have := List.all_eq_true.1 (List.all_eq_true.1 h l (List.mem_range.2 hl)) k (List.mem_range.2 hk)
  have e := el_eq_of_beqW this
  rwa [el_append] at e

theorem slE_inv {i : ℕ} (hi : i < 3) : slE (i + 3) = (slE i)⁻¹ := by
  have e : gw slW (i + 3) = invW (gw slW i) := by interval_cases i <;> rfl
  have hn : ∀ l ∈ gw slW i, l ≠ 0 := by
    have : okWord (gw slW i) = true := by interval_cases i <;> decide +kernel
    exact ok_ne this
  unfold slE
  rw [e, el_inv hn]

theorem eE_zero : eE 0 = 1 := rfl

attribute [local irreducible] Ttab eW parT genT cjW rho repsW csW witXW witYW

theorem range_of_mem {x : J} (hx : x ∈ SS) : ∃ l < 64, x = eE l := by
  refine Subgroup.closure_induction_right (p := fun x _ => ∃ l < 64, x = eE l)
    ⟨0, by norm_num, eE_zero.symm⟩ ?_ ?_ hx
  · rintro x - y hy ⟨l, hl, rfl⟩
    have : ∃ i < 3, y = slE i := by
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
    obtain ⟨i, hi, rfl⟩ := this
    have h6 : i < 6 := lt_trans hi (by norm_num)
    have e := tab_eq hl h6
    have hb := Ttab_lt l i hl h6
    exact Exists.intro _ (And.intro hb e)
  · rintro x - y hy ⟨l, hl, rfl⟩
    have : ∃ i < 3, y = slE i := by
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
    obtain ⟨i, hi, rfl⟩ := this
    have h6 : i + 3 < 6 := by linarith
    have e := tab_eq hl h6
    have hb := Ttab_lt l (i + 3) hl h6
    rw [slE_inv hi] at e
    exact Exists.intro _ (And.intro hb e)

theorem slE_mem {k : ℕ} (hk : k < 6) : slE k ∈ SS := by
  by_cases h3 : k < 3
  · apply Subgroup.subset_closure
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have : k = (k - 3) + 3 := by omega
    rw [this, slE_inv (by omega)]
    apply inv_mem
    apply Subgroup.subset_closure
    have : k - 3 < 3 := by omega
    interval_cases hh : (k - 3)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem eE_mem : ∀ l, l < 64 → eE l ∈ SS := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · rw [eE_zero]; exact one_mem _
    have hp := chkPar_true
    unfold chkPar at hp
    have := List.all_eq_true.1 hp (l - 1) (List.mem_range.2 (by omega))
    rw [show l - 1 + 1 = l by omega] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨⟨hlt, htab⟩, hg1⟩, hg6⟩ := this
    have hpl : parT.getD l 0 < 64 := by omega
    have e := tab_eq (l := parT.getD l 0) (k := genT.getD l 1 - 1) hpl (by omega)
    rw [htab] at e
    rw [← e]
    exact mul_mem (ih _ hlt hpl) (slE_mem (by omega))

theorem eE_inj {i j : ℕ} (hi : i < 64) (hj : j < 64) (h : eE i = eE j) : i = j := by
  have hd := chkDistinct_true
  unfold chkDistinct at hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := List.all_eq_true.1 (List.all_eq_true.1 hd j (List.mem_range.2 hj)) i (List.mem_range.2 hlt)
    exact el_ne_of_beqW this h.symm
  · have := List.all_eq_true.1 (List.all_eq_true.1 hd i (List.mem_range.2 hi)) j (List.mem_range.2 hgt)
    exact el_ne_of_beqW this h

theorem card_SS : Nat.card SS = 64 := by
  let f : Fin 64 → J := fun l => eE l
  have hf : Function.Injective f := fun a b h => Fin.ext (eE_inj a.2 b.2 h)
  have e1 : (SS : Set J) = Set.range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, rfl⟩ := range_of_mem hx
      exact ⟨⟨l, hl⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      exact eE_mem l l.2
  have : Nat.card (SS : Set J) = Nat.card (Set.range f) := by rw [e1]
  have h2 : Nat.card (Set.range f) = 64 := by
    rw [← Nat.card_congr (Equiv.ofInjective f hf)]; simp
  exact this.trans h2

theorem SS_le_CC : SS ≤ CC := by
  refine (Subgroup.closure_le CC).2 ?_
  have hs := letters_ok.2.2.1
  intro y hy
  rcases hy with rfl | rfl | rfl
  · exact el_mem_C _ (ok_gw hs 0)
  · exact el_mem_C _ (ok_gw hs 1)
  · exact el_mem_C _ (ok_gw hs 2)

end CFSG.LeanEval.Ore.J4P5
