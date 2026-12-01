module

public import LeanEval.Ore.Sporadic.Fi23.Model

/-!
# Fi23 on 31671 points: Schreier tree facts for `Gp`

The chain base is `0,…,5`.  Trees are the corpus kernel tables `PTSJ i` (points), `POSJ i`,
`PARJ i` (parent), `LABJ i` (letter), `CNT i` (size), read with `r32`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum CFSG.KS.TBfs

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The base of the stabiliser chain is `0, 1, …, 5`. -/
theorem chainBase_get : ∀ i < 6, chainBase[i]! = i := by decide

/-- An element of `J` fixing the first `i` base points lies in the `i`-th stabiliser level `lvl i`. -/
theorem mem_lvl_of_fix (g : J) : ∀ i ≤ 6, (∀ j < i, idx 31671 g j = j) → g ∈ lvl i := by
  intro i
  induction i with
  | zero => intro _ _; exact mem_lvl_zero g
  | succ i ih =>
    intro hi hfix
    have hg : g ∈ lvl i := ih (by omega) fun j hj => hfix j (by omega)
    have := (chain_facts'.2.1 i (by rw [chainBase_size]; omega) g hg).1
    apply this
    rw [chainBase_get i (by omega)]
    exact hfix i (by omega)

/-- The sixth stabiliser level is trivial: the six base points form a base. -/
theorem lvl_six : lvl 6 = ⊥ := by
  have h := chain_facts'.2.2 6 (le_of_eq chainBase_size.symm)
  rw [chainBase_size, Finset.Ico_self, Finset.prod_empty] at h
  exact Subgroup.eq_bot_of_card_eq _ h

/-- An element of `J` fixing all six base points is the identity. -/
theorem base_eq_one (g : J) (h : ∀ j < 6, idx 31671 g j = j) : g = 1 := by
  have := mem_lvl_of_fix g 6 le_rfl h
  rw [lvl_six] at this
  exact this

/-- If `g` fixes the first `i` base points, the image of the base point `i` is one of the points of the `i`-th Schreier tree. -/
theorem orbit_mem (g : J) (i : ℕ) (hi : i < 6) (h : ∀ j < i, idx 31671 g j = j) :
    ∃ k < trees[i]!.pts.size, ap trees[i]!.pts k = idx 31671 g i := by
  have hg : g ∈ lvl i := mem_lvl_of_fix g i hi.le h
  have hT := chain_facts'.1 i (by rw [chainBase_size]; exact hi)
  have hmem := (hT.mem_orbit_iff (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin 31671))).1
    ⟨⟨g, hg⟩, rfl⟩
  have hb : chainBase[i]! = i := chainBase_get i hi
  obtain ⟨k, hk, hkp⟩ := hmem
  refine ⟨k, hk, ?_⟩
  rw [hkp]
  have : (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin 31671)).val = idx 31671 g i := by
    rw [smul_val_eq_idx]
    simp only [hb]
  exact this

/-- The Schreier trees are the arrays built from the kernel tables `PTSJ`, `POSJ`, `PARJ`, `LABJ`, `CNT`. -/
theorem trees_eq : trees = Array.ofFn (n := 6) (fun i => tbfsRec 31671 (CNT i.val) (PTSJ i.val)
    (POSJ i.val) (PARJ i.val) (LABJ i.val)) := by
  unfold trees
  rw [letters_eq]
  exact (chain_eq hcard).1

/-- The point array of the `i`-th Schreier tree is read from the table `PTSJ i`. -/
theorem trees_pts (i : ℕ) (hi : i < 6) :
    trees[i]!.pts = Array.ofFn (n := CNT i) (fun k => UInt32.ofNat (r32 (PTSJ i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

/-- `x ∈ Gp` fixing base points `< i` sends `i` into the point list of tree `i`. -/
theorem orbit_mem' (g : J) (i : ℕ) (hi : i < 6) (h : ∀ j < i, idx 31671 g j = j) :
    ∃ k < CNT i, r32 (PTSJ i) k = idx 31671 g i := by
  obtain ⟨k, hk, hkp⟩ := orbit_mem g i hi h
  rw [trees_pts i hi] at hk hkp
  have hk' : k < CNT i := by simpa using hk
  refine ⟨k, hk', ?_⟩
  rw [← hkp, ap_ofFn hk']

/-- The parent array of the `i`-th Schreier tree is read from the table `PARJ i`. -/
theorem trees_par (i : ℕ) (hi : i < 6) :
    trees[i]!.par = Array.ofFn (n := CNT i) (fun k => UInt32.ofNat (r32 (PARJ i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

/-- The letter array of the `i`-th Schreier tree is read from the table `LABJ i`. -/
theorem trees_lab (i : ℕ) (hi : i < 6) :
    trees[i]!.lab = Array.ofFn (n := CNT i) (fun k => UInt32.ofNat (r32 (LABJ i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

/-- The `i`-th Schreier tree has `CNT i` points. -/
theorem trees_size (i : ℕ) (hi : i < 6) : trees[i]!.pts.size = CNT i := by
  rw [trees_pts i hi]; simp

/-- The position array of the `i`-th Schreier tree is read from the table `POSJ i`. -/
theorem trees_pos (i : ℕ) (hi : i < 6) :
    trees[i]!.pos = Array.ofFn (n := 31671) (fun z => UInt32.ofNat (r32 (POSJ i) z.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  simp only [tbfsRec]

/-- Array lookup in the position array of the `i`-th tree agrees with the table `POSJ i`. -/
theorem ap_pos {i z : ℕ} (hi : i < 6) (hz : z < 31671) : ap trees[i]!.pos z = r32 (POSJ i) z := by
  rw [trees_pos i hi, ap_ofFn hz]

/-- Array lookup in the parent array of the `i`-th tree agrees with the table `PARJ i`. -/
theorem ap_par {i k : ℕ} (hi : i < 6) (hk : k < CNT i) : ap trees[i]!.par k = r32 (PARJ i) k := by
  rw [trees_par i hi, ap_ofFn hk]

/-- Array lookup in the letter array of the `i`-th tree agrees with the table `LABJ i`. -/
theorem ap_lab {i k : ℕ} (hi : i < 6) (hk : k < CNT i) : ap trees[i]!.lab k = r32 (LABJ i) k := by
  rw [trees_lab i hi, ap_ofFn hk]

/-- Array lookup in the point array of the `i`-th tree agrees with the table `PTSJ i`. -/
theorem ap_pts {i k : ℕ} (hi : i < 6) (hk : k < CNT i) : ap trees[i]!.pts k = r32 (PTSJ i) k := by
  rw [trees_pts i hi, ap_ofFn hk]

/-- The Schreier-tree transversal `τ_{i,k}` (product of letters along the path to `k`). -/
@[expose] noncomputable def tauG (i k : ℕ) : J := treeG trees[i]! (pairG gs) k

/-- The transversal element of index `0` at every level is the identity. -/
theorem tauG_zero (i : ℕ) : tauG i 0 = 1 := treeG_zero _ _

/-- An element of the `i`-th stabiliser level fixes the first `i` base points. -/
theorem lvl_fix {i : ℕ} (hi : i ≤ 6) {g : J} (hg : g ∈ lvl i) {j : ℕ} (hj : j < i) :
    idx 31671 g j = j := by
  have hj6 : j < 6 := by omega
  have h1 : g ∈ lvl (j + 1) := by
    have := levelGroup_anti (letters := letters) (base := chainBase) (pairG gs) (show j + 1 ≤ i by omega)
    exact this hg
  have h0 : g ∈ lvl j := levelGroup_anti (letters := letters) (base := chainBase) (pairG gs) (show j ≤ j + 1 by omega) h1
  have := (chain_facts'.2.1 j (by rw [chainBase_size]; exact hj6) g h0).2 h1
  rw [chainBase_get j hj6] at this
  exact this

end CFSG.LeanEval.Ore.Fi23S
