module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbMain0
public import LeanEval.Ore.Sporadic.M3B.OrderA.Upper

/-!
# M-3B P9: the upper bound `|ρ(H0)| ≤ 2 * |Suz|` from the verified BSGS
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

private theorem hp3 : (3 : ℕ) ≤ 128 := by norm_num
private theorem hD3 : 12 * (3 * 3) < 128 := by norm_num
private theorem hidP : idP = cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) := rfl

@[expose] noncomputable def gf (K : ℕ) : ℕ → GL (Fin 12) (ZMod 3) :=
  if K = 0 then g0 else if K = 1 then g1 else if K = 2 then g2 else g3
@[expose] def mf (K : ℕ) : ℕ := if K = 0 then 3 else 4
@[expose] def letMf (K : ℕ) : List ℕ :=
  if K = 0 then letM0 else if K = 1 then letM1 else if K = 2 then letM2 else letM3
@[expose] def Yf (K : ℕ) : Set (GL (Fin 12) (ZMod 3)) :=
  if K < 4 then {x | ∃ l < mf K, x = gf K l} else ∅

theorem hletf : ∀ K < 4, ∀ l < mf K, (letMf K).getD l 0 =
    cM 128 ((gf K l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro K hK l hl
  interval_cases K
  · exact hlet0 l (by simpa [mf] using hl)
  · exact (hlet1 l (by simpa [mf] using hl)).1
  · exact (hlet2 l (by simpa [mf] using hl)).1
  · exact hlet3 l (by simpa [mf] using hl)

theorem Yf_eq : ∀ K < 4, Kof (gf K) (mf K) = Subgroup.closure (Yf K) := by
  intro K hK
  simp only [Kof, Yf, if_pos hK]

theorem hmono : ∀ i, i < 4 → Yf (i + 1) ⊆ Subgroup.closure (Yf i) := by
  intro i hi
  by_cases h3 : i = 3
  · subst h3; simp [Yf]
  · have hi3 : i < 3 := by omega
    rw [← Yf_eq i hi]
    intro x hx
    simp only [Yf, if_pos (show i + 1 < 4 by omega)] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    interval_cases i
    · exact nextG_mem g0 3 wl1 hw1 (Subgroup.subset_closure ⟨l, by simpa [mf, wl1_len] using hl, rfl⟩)
    · exact nextG_mem g1 4 wl2 hw2 (Subgroup.subset_closure ⟨l, by simpa [mf, wl2_len] using hl, rfl⟩)
    · exact nextG_mem g2 4 wl3 hw3 (Subgroup.subset_closure ⟨l, by simpa [mf, wl3_len] using hl, rfl⟩)

def csA0 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g0 letM0 3 XA0 Am0 hlet0 1092 famA0
def csB0 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g0 letM0 3 XB0 Bm0 hlet0 1089 famB0
def pairs_spec0 := pairsChk_spec 1092 1089 pairs0 65520 pairsOK0 (by decide +kernel)
theorem rel0 : ∀ k < 65520, P0.tm k =
    cM 128 ((G0.Tg k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  factG_rel hp3 hD3 g0 XA0 XB0 1092 1089 Am0 Bm0 pairs0 65520 (csA0).2 (csB0).2 pairs_spec0
theorem mem0 : ∀ k < 65520, G0.Tg k ∈ Kof g0 3 :=
  fact_mem g0 3 (Kof g0 3) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) XA0 XB0 1092 1089 pairs0 65520
    (fun a ha => ⟨((csA0).1 a ha).2, ((csA0).1 a ha).1⟩) (fun a ha => ⟨((csB0).1 a ha).2, ((csB0).1 a ha).1⟩) pairs_spec0
theorem one0 : G0.Tg 0 = 1 := fact_one g0 XA0 XB0 pairs0 65520 (by norm_num) pair0_0

def csA1 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g1 letM1 4 XA1 Am1 (fun l hl => (hlet1 l hl).1) 1364 famA1
def csB1 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g1 letM1 4 XB1 Bm1 (fun l hl => (hlet1 l hl).1) 334 famB1
def pairs_spec1 := pairsChk_spec 1364 334 pairs1 12672 pairsOK1 (by decide +kernel)
theorem rel1 : ∀ k < 12672, P1.tm k =
    cM 128 ((G1.Tg k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  factG_rel hp3 hD3 g1 XA1 XB1 1364 334 Am1 Bm1 pairs1 12672 (csA1).2 (csB1).2 pairs_spec1
theorem mem1 : ∀ k < 12672, G1.Tg k ∈ Kof g1 4 :=
  fact_mem g1 4 (Kof g1 4) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) XA1 XB1 1364 334 pairs1 12672
    (fun a ha => ⟨((csA1).1 a ha).2, ((csA1).1 a ha).1⟩) (fun a ha => ⟨((csB1).1 a ha).2, ((csB1).1 a ha).1⟩) pairs_spec1
theorem one1 : G1.Tg 0 = 1 := fact_one g1 XA1 XB1 pairs1 12672 (by norm_num) pair0_1

def csA2 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g2 letM2 4 XA2 Am2 (fun l hl => (hlet2 l hl).1) 359 famA2
theorem rel2 : ∀ k < 360, P2.tm k =
    cM 128 ((G2.Tg k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  directG_rel g2 XA2 359 Am2 360 (csA2).2 (by norm_num)
theorem mem2 : ∀ k < 360, G2.Tg k ∈ Kof g2 4 :=
  direct_mem g2 4 (Kof g2 4) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) XA2 359 360
    (fun a ha => ⟨((csA2).1 a ha).2, ((csA2).1 a ha).1⟩) (by norm_num)
theorem one2 : G2.Tg 0 = 1 := by simp [G2, directG, famG]

def csA3 := famChk_spec (D := 128) (p := 3) (d := 12) hp3 hD3 idP hidP g3 letM3 4 XA3 Am3 hlet3 2 famA3
theorem rel3 : ∀ k < 3, P3.tm k =
    cM 128 ((G3.Tg k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  directG_rel g3 XA3 2 Am3 3 (csA3).2 (by norm_num)
theorem mem3 : ∀ k < 3, G3.Tg k ∈ Kof g3 4 :=
  direct_mem g3 4 (Kof g3 4) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) XA3 2 3
    (fun a ha => ⟨((csA3).1 a ha).2, ((csA3).1 a ha).1⟩) (by norm_num)
theorem one3 : G3.Tg 0 = 1 := by simp [G3, directG, famG]

theorem hn_all : ∀ a, (GL' a).n = (PL a).n := by
  intro a
  simp only [GL', PL]
  split_ifs <;> rfl

theorem hrel_all : ∀ a, ∀ k < (PL a).n, (PL a).tm k =
    cM 128 (((GL' a).Tg k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro a k hk
  by_cases h0 : a = 0
  · subst h0; exact rel0 k hk
  by_cases h1 : a = 1
  · subst h1; exact rel1 k hk
  by_cases h2 : a = 2
  · subst h2; exact rel2 k hk
  by_cases h3 : a = 3
  · subst h3; exact rel3 k hk
  · simp [PL, h0, h1, h2, h3] at hk

theorem hone_all : ∀ i, i < 4 → ∃ k, k < (GL' i).n ∧ (GL' i).Tg k = 1 := by
  intro i hi
  interval_cases i
  · exact ⟨0, (by show 0 < 65520; norm_num), one0⟩
  · exact ⟨0, (by show 0 < 12672; norm_num), one1⟩
  · exact ⟨0, (by show 0 < 360; norm_num), one2⟩
  · exact ⟨0, (by show 0 < 3; norm_num), one3⟩

theorem hT_all : ∀ i, i < 4 → ∀ k, k < (GL' i).n → (GL' i).Tg k ∈ Subgroup.closure (Yf i) := by
  intro i hi k hk
  rw [← Yf_eq i hi]
  interval_cases i
  · exact mem0 k hk
  · exact mem1 k hk
  · exact mem2 k hk
  · exact mem3 k hk

theorem scAll : ∀ K, K < 4 → ∀ l, l < mf K → ∃ chunks : List (ℕ × ℕ),
    sweepChunks 128 3 12 idP PL K (3 - K) ((letMf K).getD l 0) chunks 0 = true := by
  intro K hK l hl
  interval_cases K
  · have hl' : l < 3 := by simpa [mf] using hl
    interval_cases l
    · exact ⟨_, sc0_0⟩
    · exact ⟨_, sc0_1⟩
    · exact ⟨_, sc0_2⟩
  · have hl' : l < 4 := by simpa [mf] using hl
    interval_cases l
    · exact ⟨_, sc1_0⟩
    · exact ⟨_, sc1_1⟩
    · exact ⟨_, sc1_2⟩
    · exact ⟨_, sc1_3⟩
  · have hl' : l < 4 := by simpa [mf] using hl
    interval_cases l
    · exact ⟨_, sc2_0⟩
    · exact ⟨_, sc2_1⟩
    · exact ⟨_, sc2_2⟩
    · exact ⟨_, sc2_3⟩
  · have hl' : l < 4 := by simpa [mf] using hl
    interval_cases l
    · exact ⟨_, sc3_0⟩
    · exact ⟨_, sc3_1⟩
    · exact ⟨_, sc3_2⟩
    · exact ⟨_, sc3_3⟩

theorem hS_all : ∀ i, i < 4 → ∀ x ∈ Yf i, ∀ k, k < (GL' i).n → ∃ H : ℕ, H % 2 ^ 20 < (GL' i).n ∧
    chainOK PL (i + 1) (3 - i) (H / 2 ^ 20) = true ∧
    x * (GL' i).Tg k = (GL' i).Tg (H % 2 ^ 20) * prodG GL' (i + 1) (3 - i) (H / 2 ^ 20) := by
  intro i hi x hx k hk
  simp only [Yf, if_pos hi] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨chunks, hc⟩ := scAll i hi l hl
  have hxm := hletf i hi l hl
  rw [hxm] at hc
  exact sweepChunks_spec idP hp3 hD3 hidP GL' PL hrel_all hn_all i (3 - i) (gf i l) chunks 0 hc k
    (Nat.zero_le _) hk

/-- the upper bound for the group generated by the level-0 letters -/
theorem card_closure_Y0_le : Nat.card (Subgroup.closure (Yf 0)) ≤ 65520 * (12672 * (360 * 3)) := by
  have := bsgs_bound Yf GL' PL hn_all hmono hone_all hT_all hS_all (by simp [Yf])
  simpa [GL', G0, G1, G2, G3, directG, factG] using this

end CFSG.LeanEval.Ore.M3B
