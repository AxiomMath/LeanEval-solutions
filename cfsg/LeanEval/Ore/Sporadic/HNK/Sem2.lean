module

public import LeanEval.Ore.Sporadic.HNK.Sem1

/-!
# HN chain: interface lemmas for the letters `lp` (points, membership, inverses, fixed points)
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.F5 CFSG.Sporadic.F5.Native

set_option maxRecDepth 100000

/-- the point `p % 1140000` of `X` -/
@[expose] def pt (p : ℕ) : X := ⟨p % 1140000, by rw [hnN]; exact Nat.mod_lt _ (by norm_num)⟩

theorem pt_val {p : ℕ} (h : p < 1140000) : (pt p).val = p := Nat.mod_eq_of_lt h

theorem pt_val_lt (x : X) : pt x.val = x := Fin.ext (pt_val x.isLt)

theorem lp0_mem {l : ℕ} (hl : l < 4) : lp0 l ∈ PH := by
  have h0 : a0 ∈ PH := Subgroup.subset_closure (by simp)
  have h1 : a1 ∈ PH := Subgroup.subset_closure (by simp)
  rcases l with _ | _ | _ | _ | l
  · exact h0
  · exact inv_mem h0
  · exact h1
  · exact inv_mem h1
  · omega

theorem lp1_mem : ∀ l < 8, lp1 l ∈ PH := by
  intro l hl
  have hw : ∀ w : List ℕ, (∀ l ∈ w, l < 4) → (w.map lp0).prod ∈ PH := fun w hw =>
    list_prod_mem (fun g hg => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact lp0_mem (hw l hl))
  by_cases h4 : l < 4
  · rw [lp1_lt4 h4]; exact lp0_mem h4
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | l
  all_goals first | omega | skip
  · exact hw _ words_ok.1
  · exact inv_mem (hw _ words_ok.1)
  · exact hw _ words_ok.2.1
  · exact inv_mem (hw _ words_ok.2.1)

theorem lp_mem : ∀ l < 12, lp l ∈ PH := by
  intro l hl
  have hw : ∀ w : List ℕ, (∀ l ∈ w, 4 ≤ l ∧ l < 8) → (w.map lp1).prod ∈ PH := fun w hw =>
    list_prod_mem (fun g hg => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact lp1_mem l (hw l hl).2)
  by_cases h8 : l < 8
  · rw [lp_lt8 h8]; exact lp1_mem l h8
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l
    all_goals first | omega | skip
    · exact hw _ words_ok.2.2.1
    · exact inv_mem (hw _ words_ok.2.2.1)
    · exact hw _ words_ok.2.2.2
    · exact inv_mem (hw _ words_ok.2.2.2)

theorem lp_inv : ∀ l < 12, lp (l ^^^ 1) = (lp l)⁻¹ := by
  intro l hl
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l
  all_goals first | omega | skip
  · show lp 1 = (lp 0)⁻¹; rfl
  · show lp 0 = (lp 1)⁻¹; show lp0 0 = (lp0 1)⁻¹; simp [lp0, Ore.HNFix.letter]
  · show lp 3 = (lp 2)⁻¹; rfl
  · show lp 2 = (lp 3)⁻¹; show lp0 2 = (lp0 3)⁻¹; simp [lp0, Ore.HNFix.letter]
  · show lp 5 = (lp 4)⁻¹; rfl
  · show lp 4 = (lp 5)⁻¹; show lp1 4 = (lp1 5)⁻¹; simp [lp1]
  · show lp 7 = (lp 6)⁻¹; rfl
  · show lp 6 = (lp 7)⁻¹; show lp1 6 = (lp1 7)⁻¹; simp [lp1]
  · show lp 9 = (lp 8)⁻¹; rfl
  · show lp 8 = (lp 9)⁻¹; simp [lp]
  · show lp 11 = (lp 10)⁻¹; rfl
  · show lp 10 = (lp 11)⁻¹; simp [lp]

theorem lp_apply (F : Facts) {l : ℕ} (hl : l < 12) {p : ℕ} (hp : p < 1140000) :
    lp l (pt p) = pt (LJ l p) := by
  have h := LJ_sem F l hl (pt p)
  rw [pt_val hp] at h
  apply Fin.ext
  rw [← h, pt_val (F.bnd l hl p hp)]

theorem lp_fix0 (F : Facts) {l : ℕ} (hl : 4 ≤ l) (hl' : l < 12) : lp l x0 = x0 := by
  have h := LJ_sem F l hl' x0
  have h0 : LJ l 0 = 0 := F.fix0 l hl hl'
  exact Fin.ext (by rw [← h]; exact h0)

theorem lp_fix1 (F : Facts) {l : ℕ} (hl : 8 ≤ l) (hl' : l < 12) : lp l (pt 1) = pt 1 := by
  rw [lp_apply F hl' (by norm_num)]
  rw [F.fix1 l hl hl']

end CFSG.LeanEval.Ore.HNK
