module

public import LeanEval.Ore.Sporadic.HNE.C4All
public import LeanEval.Ore.Sporadic.HNE.C4Twins

set_option maxRecDepth 100000

/-!
# `C(2B)`: exported statements

For each of the 13 classes of `HN` with a representative `r_cls = evalWord (hGen 4 ·) w_cls` in the
ATLAS maximal subgroup `C(2B) = <hGen 4 0, hGen 4 1>`, the centraliser bound `|C_JH(r)| ≤ c`, and the
pairwise non-conjugacy of the twin pairs.
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier

theorem hg4_eq {i : ℕ} (hi : i < 2) : hg4 i = hGen 4 i := by
  unfold hg4
  by_cases h0 : i = 0
  · subst h0; simp
  · have h1 : i = 1 := by omega
    subst h1; simp

theorem letterVal_hg4 {l : ℤ} (hl : okLetter l) :
    letterVal hg4 l = letterVal (fun i => hGen 4 i) l := by
  have h1 : l.toNat - 1 < 2 := by rcases hl with rfl | rfl | rfl | rfl <;> decide
  have h2 : (-l).toNat - 1 < 2 := by rcases hl with rfl | rfl | rfl | rfl <;> decide
  unfold letterVal
  split_ifs
  · exact hg4_eq h1
  · rw [hg4_eq h2]

theorem evalWord_hg4_hGen (w : List ℤ) (hw : ∀ l ∈ w, okLetter l) :
    evalWord hg4 w = evalWord (fun i => hGen 4 i) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [evalWord_cons, evalWord_cons, ih (fun l' hl' => hw l' (by simp [hl'])),
      letterVal_hg4 (hw l (by simp))]

theorem hcent_C2B_4c :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w4c} : Set JH)) ≤ 3840 := by
  rw [← evalWord_hg4_hGen _ ok4c]; exact cent4c

theorem hcent_C2B_10c :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w10c} : Set JH)) ≤ 800 := by
  rw [← evalWord_hg4_hGen _ ok10c]; exact cent10c

theorem hcent_C2B_10d :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w10d} : Set JH)) ≤ 600 := by
  rw [← evalWord_hg4_hGen _ ok10d]; exact cent10d

theorem hcent_C2B_10e :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w10e} : Set JH)) ≤ 600 := by
  rw [← evalWord_hg4_hGen _ ok10e]; exact cent10e

theorem hcent_C2B_10g :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w10g} : Set JH)) ≤ 100 := by
  rw [← evalWord_hg4_hGen _ ok10g]; exact cent10g

theorem hcent_C2B_10h :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w10h} : Set JH)) ≤ 100 := by
  rw [← evalWord_hg4_hGen _ ok10h]; exact cent10h

theorem hcent_C2B_12c :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w12c} : Set JH)) ≤ 12 := by
  rw [← evalWord_hg4_hGen _ ok12c]; exact cent12c

theorem hcent_C2B_20a :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w20a} : Set JH)) ≤ 80 := by
  rw [← evalWord_hg4_hGen _ ok20a]; exact cent20a

theorem hcent_C2B_20b :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w20b} : Set JH)) ≤ 80 := by
  rw [← evalWord_hg4_hGen _ ok20b]; exact cent20b

theorem hcent_C2B_20d :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w20d} : Set JH)) ≤ 20 := by
  rw [← evalWord_hg4_hGen _ ok20d]; exact cent20d

theorem hcent_C2B_20e :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w20e} : Set JH)) ≤ 20 := by
  rw [← evalWord_hg4_hGen _ ok20e]; exact cent20e

theorem hcent_C2B_30b :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w30b} : Set JH)) ≤ 30 := by
  rw [← evalWord_hg4_hGen _ ok30b]; exact cent30b

theorem hcent_C2B_30c :
    Nat.card (Subgroup.centralizer ({evalWord (fun i => hGen 4 i) w30c} : Set JH)) ≤ 30 := by
  rw [← evalWord_hg4_hGen _ ok30c]; exact cent30c

theorem hnc_C2B_10d_10e :
    ¬ IsConj (evalWord (fun i => hGen 4 i) w10d : JH) (evalWord (fun i => hGen 4 i) w10e : JH) := by
  rw [← evalWord_hg4_hGen _ ok10d, ← evalWord_hg4_hGen _ ok10e]; exact twin10d_10e

theorem hnc_C2B_10g_10h :
    ¬ IsConj (evalWord (fun i => hGen 4 i) w10g : JH) (evalWord (fun i => hGen 4 i) w10h : JH) := by
  rw [← evalWord_hg4_hGen _ ok10g, ← evalWord_hg4_hGen _ ok10h]; exact twin10g_10h

theorem hnc_C2B_20a_20b :
    ¬ IsConj (evalWord (fun i => hGen 4 i) w20a : JH) (evalWord (fun i => hGen 4 i) w20b : JH) := by
  rw [← evalWord_hg4_hGen _ ok20a, ← evalWord_hg4_hGen _ ok20b]; exact twin20a_20b

theorem hnc_C2B_20d_20e :
    ¬ IsConj (evalWord (fun i => hGen 4 i) w20d : JH) (evalWord (fun i => hGen 4 i) w20e : JH) := by
  rw [← evalWord_hg4_hGen _ ok20d, ← evalWord_hg4_hGen _ ok20e]; exact twin20d_20e

theorem hnc_C2B_30b_30c :
    ¬ IsConj (evalWord (fun i => hGen 4 i) w30b : JH) (evalWord (fun i => hGen 4 i) w30c : JH) := by
  rw [← evalWord_hg4_hGen _ ok30b, ← evalWord_hg4_hGen _ ok30c]; exact twin30b_30c

end CFSG.LeanEval.Ore.HNE
