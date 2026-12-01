module

public import LeanEval.Ore.Sporadic.HNK.Scan
public import LeanEval.Ore.Sporadic.HNK.Sem2
public import LeanEval.Ore.Sporadic.HNW.Cent25

/-!
# HN: from the kernel scan count to `|C_PH(wordPH rep)| ≤ c`

`hcent_of_scan`: for a word `hw` over the 12 chain letters and a representative word `rep` over `0..3`, put
`W = invW hw ++ rep ++ hw` and `G = wA W` (the table-evaluated word).  If `G 0 = 1`, `G (G 0) = 3` and the scan count
`aliveCnt G G G (G ∘ G) 0 1140000` is at most `c`, then `|C_PH(wordPH rep)| ≤ c`.  The conjugator is the
`PH` element `(hw.map lp).prod`.
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNK CFSG.LeanEval.Ore.HNCls

/-- inverse of a word over the 12 chain letters -/
@[expose] def invW (w : List ℕ) : List ℕ := (w.map (fun l => l ^^^ 1)).reverse

theorem prod_inv_lp (w : List ℕ) (hw : ∀ l ∈ w, l < 12) :
    ((w.map lp).prod)⁻¹ = ((invW w).map lp).prod := by
  induction w with
  | nil => simp [invW]
  | cons l w ih =>
    have hl : l < 12 := hw l (List.mem_cons_self ..)
    have ih' := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, ih', invW, List.reverse_cons, List.map_append,
      List.prod_append, List.map_reverse, List.map_map, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rw [lp_inv l hl]

theorem lp_mem_prod (w : List ℕ) (hw : ∀ l ∈ w, l < 12) : (w.map lp).prod ∈ PH := by
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (lp_mem l (hw l (List.mem_cons_self ..)))
      (ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')))

theorem wordPerm_eq_lp (rep : List ℕ) (hrep : ∀ l ∈ rep, l < 4) :
    Ore.HNFix.wordPerm rep = (rep.map lp).prod := by
  unfold Ore.HNFix.wordPerm
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [lp_lt4 (hrep l hl)]; rfl

theorem xor1_lt {l : ℕ} (h : l < 12) : l ^^^ 1 < 12 := by
  interval_cases l <;> decide

theorem wA_eq (F : Facts) (W : List ℕ) (hW : ∀ l ∈ W, l < 12) {z : ℕ} (hz : z < 1140000) :
    wA W z = (((W.map lp).prod) (pt z)).val := by
  have := wA_sem (L := lp) (w := W) (fun l hl x => LJ_sem F l (hW l hl) x) (pt z)
  rwa [pt_val hz] at this

theorem hcent_of_scan (F : Facts) (hw rep : List ℕ) (hhw : ∀ l ∈ hw, l < 12) (hrep : ∀ l ∈ rep, l < 4)
    (c : ℕ) (h1 : wA (invW hw ++ rep ++ hw) 0 = 1)
    (h2 : wA (invW hw ++ rep ++ hw) (wA (invW hw ++ rep ++ hw) 0) = 3)
    (hc : aliveCnt (wA (invW hw ++ rep ++ hw)) (wA (invW hw ++ rep ++ hw)) (wA (invW hw ++ rep ++ hw))
      (fun z => wA (invW hw ++ rep ++ hw) (wA (invW hw ++ rep ++ hw) z)) 0 1140000 ≤ c) :
    Nat.card (Subgroup.centralizer ({wordPH rep} : Set PH)) ≤ c := by
  set W := invW hw ++ rep ++ hw with hWdef
  have hinv : ∀ l ∈ invW hw, l < 12 := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
    exact xor1_lt (hhw l' hl')
  have hW : ∀ l ∈ W, l < 12 := by
    intro l hl
    simp only [hWdef, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hinv l hl
    · exact lt_trans (hrep l hl) (by norm_num)
    · exact hhw l hl
  set hP : PH := ⟨(hw.map lp).prod, lp_mem_prod hw hhw⟩ with hPdef
  set σ : Equiv.Perm X := (W.map lp).prod with hσdef
  have hσ : ((hP⁻¹ * wordPH rep * hP : PH) : Equiv.Perm X) = σ := by
    have e1 : ((hP⁻¹ : PH) : Equiv.Perm X) = ((invW hw).map lp).prod := by
      rw [← prod_inv_lp hw hhw]; rfl
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e1, coe_wordPH, wordPerm_eq_lp rep hrep, hσdef, hWdef,
      List.map_append, List.map_append, List.prod_append, List.prod_append]
  have hG : ∀ z < 1140000, wA W z = (σ (pt z)).val := fun z hz => wA_eq F W hW hz
  have hA2 : ∀ z < 1140000, wA W (wA W z) = ((σ ^ 2) (pt z)).val := by
    intro z hz
    have hz' : wA W z < 1140000 := by rw [hG z hz]; exact (σ (pt z)).isLt
    rw [wA_eq F W hW hz', hG z hz, pt_val_lt, pow_two, Equiv.Perm.mul_apply]
  have e1 : (σ ^ 1) x0 = pt 1 := by
    rw [pow_one, ← pt_zero]
    apply Fin.ext
    rw [← hG 0 (by norm_num), h1, pt_val (by norm_num)]
  have e2 : (σ ^ 2) x0 = pt 3 := by
    rw [pow_two, Equiv.Perm.mul_apply, ← pt_zero]
    have a1 : σ (pt 0) = pt 1 := by
      apply Fin.ext
      rw [← hG 0 (by norm_num), h1, pt_val (by norm_num)]
    rw [a1]
    apply Fin.ext
    rw [← hG 1 (by norm_num), pt_val (by norm_num)]
    have : wA W 1 = 3 := by rw [← h1]; exact h2
    rw [this]
  have hs := scan_sound F σ σ 1 2 (wA W) (wA W) (wA W) (fun z => wA W (wA W z)) hG hG
    (fun z hz => by rw [pow_one]; exact hG z hz) hA2 e1 e2
  refine cent_le_of_ncard (g := wordPH rep) (h := hP) (c := c) ?_
  rw [hσ]
  exact hs.trans hc

end CFSG.LeanEval.Ore.HNW
