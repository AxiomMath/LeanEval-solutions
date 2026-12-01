module

public import LeanEval.Ore.Sporadic.HNCls.Bridge1
public import CFSG.Sporadic.HN.Local.TypeFacts
public import Certificates.Data.CFSGNative.HN.Local.InvData
import all CFSG.Sporadic.HN.Local.TypeFacts

/-!
# Bridge, part 2: the Local words `wG 2`, `wG 3` as words in `a0, a1`
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.F5 CFSG.Blueprint CFSG.Sporadic.HN.Local CFSG.Sporadic.HN.LocalK
open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix

/-- Local seed letters (`±3` = `a^{±1}`, `±4` = `b^{±1}` inside `invWords`) as `a0, a0⁻¹, a1, a1⁻¹` codes -/
@[expose] def convZ : ℤ → ℕ
  | 3 => 0
  | -3 => 1
  | 4 => 2
  | -4 => 3
  | _ => 0

/-- the Local word of `wG j` as a Lean word -/
@[expose] def locW (j : ℕ) : List ℕ := ((CFSG.Sporadic.HN.Local.Native.invWords ())[j]!).map convZ

/-- inverse letter -/
@[expose] def invL (l : ℕ) : ℕ := if l = 0 then 1 else if l = 1 then 0 else if l = 2 then 3 else if l = 3 then 2 else l

/-- inverse word -/
@[expose] def invW (w : List ℕ) : List ℕ := (w.map invL).reverse

theorem wordPH_nil : wordPH [] = 1 := Subtype.ext rfl

theorem wordPH_append (u v : List ℕ) : wordPH (u ++ v) = wordPH u * wordPH v :=
  Subtype.ext (by simp [coe_wordPH, wordPerm_append])

theorem wordPH_cons (l : ℕ) (w : List ℕ) : wordPH (l :: w) = wordPH [l] * wordPH w := by
  rw [← wordPH_append]; rfl

theorem wordPH_prod_singles (w : List ℕ) : wordPH w = (w.map fun l => wordPH [l]).prod := by
  induction w with
  | nil => exact wordPH_nil
  | cons l w ih => rw [wordPH_cons, ih, List.map_cons, List.prod_cons]

theorem letter_inv (l : ℕ) (hl : l < 4) : wordPH [invL l] = (wordPH [l])⁻¹ := by
  interval_cases l
  · refine Subtype.ext ?_; simp [invL, coe_wordPH, wordPerm, letter]
  · refine Subtype.ext ?_; simp [invL, coe_wordPH, wordPerm, letter]
  · refine Subtype.ext ?_; simp [invL, coe_wordPH, wordPerm, letter]
  · refine Subtype.ext ?_; simp [invL, coe_wordPH, wordPerm, letter]

theorem wordPH_invW (w : List ℕ) (hw : ∀ l ∈ w, l < 4) : wordPH (invW w) = (wordPH w)⁻¹ := by
  induction w with
  | nil => simp [invW, wordPH_nil]
  | cons l w ih =>
    have hl := hw l (by simp)
    have hw' : ∀ l ∈ w, l < 4 := fun l' h => hw l' (by simp [h])
    have e : invW (l :: w) = invW w ++ [invL l] := by simp [invW]
    rw [e, wordPH_append, ih hw', letter_inv l hl, wordPH_cons l w, mul_inv_rev]

theorem inv_words_0 : (CFSG.Sporadic.HN.Local.Native.invWords ())[0]! = [1] := by decide +kernel
theorem inv_words_1 : (CFSG.Sporadic.HN.Local.Native.invWords ())[1]! = [2] := by decide +kernel

theorem wG_zero : wG 0 = a dHN := by
  rw [wG_eq, inv_words_0]
  simp [CFSG.Sporadic.Th.wordG, letterEl, genG]

theorem wG_one : wG 1 = b dHN := by
  rw [wG_eq, inv_words_1]
  simp [CFSG.Sporadic.Th.wordG, letterEl, genG]

theorem psi_a_ph : psi (a dHN) = wordPH [0] :=
  Subtype.ext (by rw [psi_a]; simp [coe_wordPH, wordPerm, letter])

theorem psi_b_ph : psi (b dHN) = wordPH [2] :=
  Subtype.ext (by rw [psi_b]; simp [coe_wordPH, wordPerm, letter])

theorem letterEl_big (j : ℕ) (z : ℤ) (k : ℕ) (h1 : ¬ z.natAbs ≤ 2) (hk : z.natAbs - 3 = k)
    (h2 : k < j) : letterEl j z = if 0 < z then wG k else (wG k)⁻¹ := by
  unfold letterEl
  rw [hk, if_neg h1, if_pos h2]

theorem letterEl_3 (j : ℕ) (hj : 1 ≤ j) : letterEl j 3 = wG 0 :=
  (letterEl_big j 3 0 (by decide) (by decide) (by omega)).trans (if_pos (by decide))

theorem letterEl_m3 (j : ℕ) (hj : 1 ≤ j) : letterEl j (-3) = (wG 0)⁻¹ :=
  (letterEl_big j (-3) 0 (by decide) (by decide) (by omega)).trans (if_neg (by decide))

theorem letterEl_4 (j : ℕ) (hj : 2 ≤ j) : letterEl j 4 = wG 1 :=
  (letterEl_big j 4 1 (by decide) (by decide) (by omega)).trans (if_pos (by decide))

theorem letterEl_m4 (j : ℕ) (hj : 2 ≤ j) : letterEl j (-4) = (wG 1)⁻¹ :=
  (letterEl_big j (-4) 1 (by decide) (by decide) (by omega)).trans (if_neg (by decide))

theorem psi_letterEl (j : ℕ) (hj : 2 ≤ j) (z : ℤ) (hz : z = 3 ∨ z = -3 ∨ z = 4 ∨ z = -4) :
    psi (letterEl j z) = wordPH [convZ z] := by
  rcases hz with rfl | rfl | rfl | rfl
  · rw [letterEl_3 j (by omega), wG_zero, psi_a_ph]; rfl
  · rw [letterEl_m3 j (by omega), wG_zero, map_inv, psi_a_ph]
    refine Eq.trans ?_ (letter_inv 0 (by norm_num))
    rfl
  · rw [letterEl_4 j hj, wG_one, psi_b_ph]; rfl
  · rw [letterEl_m4 j hj, wG_one, map_inv, psi_b_ph]
    refine Eq.trans ?_ (letter_inv 2 (by norm_num))
    rfl

theorem convZ_lt (z : ℤ) : convZ z < 4 := by
  unfold convZ
  split <;> norm_num

theorem locW_lt (j : ℕ) : ∀ l ∈ locW j, l < 4 := by
  intro l hl
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl
  exact convZ_lt z

theorem psi_wG (j : ℕ) (hj : 2 ≤ j)
    (hw : ∀ z ∈ (CFSG.Sporadic.HN.Local.Native.invWords ())[j]!, z = 3 ∨ z = -3 ∨ z = 4 ∨ z = -4) :
    psi (wG j) = wordPH (locW j) := by
  rw [wG_eq]
  unfold CFSG.Sporadic.Th.wordG
  rw [map_list_prod, List.map_map, wordPH_prod_singles, locW, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact psi_letterEl j hj z (hw z hz)

theorem hw2 : ∀ z ∈ (CFSG.Sporadic.HN.Local.Native.invWords ())[2]!, z = 3 ∨ z = -3 ∨ z = 4 ∨ z = -4 := by
  decide +kernel

theorem hw3 : ∀ z ∈ (CFSG.Sporadic.HN.Local.Native.invWords ())[3]!, z = 3 ∨ z = -3 ∨ z = 4 ∨ z = -4 := by
  decide +kernel

theorem psi_wG2 : psi (wG 2) = wordPH (locW 2) := psi_wG 2 le_rfl hw2
theorem psi_wG3 : psi (wG 3) = wordPH (locW 3) := psi_wG 3 (by norm_num) hw3

end CFSG.LeanEval.Ore.HNCls
