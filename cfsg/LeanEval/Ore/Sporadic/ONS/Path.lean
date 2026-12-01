module

public import LeanEval.Ore.Sporadic.ONS.Tau
public import LeanEval.Ore.Sporadic.CertKitBig.Path

/-!
# O'Nan × CertKitBig: path data of the Schreier transversals (relabelled model)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Matrix
  CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CertificateChecks.KernelSpor.ONC CFSG.KS CFSG.KS.TBfs CFSG.KS.PEnum

theorem sel_size : CFSG.Sporadic.ON.letters.size = 8 := by
  rw [CFSG.Sporadic.ON.letters_size, sel_size_four]

/-- `τ_{i,k}` as an element of `J`. -/
@[expose] noncomputable def tauG (i k : ℕ) : J := treeG trees[i]! (pairG gs) k

theorem tauG_zero (i : ℕ) : tauG i 0 = 1 := treeG_zero _ _

theorem tauG_mem {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) : tauG i k ∈ lvl i := by
  have := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).treeG_mem
    (k := k) (by rw [trees_size i hi]; exact hk)
  exact this

theorem tauG_base {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) :
    idx nPts (tauG i k) (bpt i) = r32 (TPTS i) k := by
  have h := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).elt k
    (by rw [trees_size i hi]; exact hk)
  rw [chainBase_get i hi, ap_pts hi hk] at h
  exact h

theorem par_data {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) (hk0 : 0 < k) :
    r32 (TPAR i) k < k ∧ r32 (TLAB i) k < 8 ∧ pairG gs (r32 (TLAB i) k) ∈ lvl i := by
  have h := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).par k
    (by rw [trees_size i hi]; exact hk) hk0
  rw [ap_par hi hk, ap_lab hi hk] at h
  refine ⟨h.1, ?_, lG_mem h.2⟩
  have := levelLetters_lt h.2
  rw [sel_size] at this
  exact this

theorem tauG_succ {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) (hk0 : 0 < k) :
    tauG i k = pairG gs (r32 (TLAB i) k) * tauG i (r32 (TPAR i) k) := by
  have hp := (par_data hi hk hk0).1
  unfold tauG
  rw [treeG.eq_def, dif_pos ⟨hk0, by rw [ap_par hi hk]; exact hp⟩, ap_par hi hk, ap_lab hi hk]

theorem lvl_fix {i : ℕ} (hi : i ≤ 3) {g : J} (hg : g ∈ lvl i) {j : ℕ} (hj : j < i) :
    idx nPts g (bpt j) = bpt j := by
  have hj3 : j < 3 := by omega
  have h1 : g ∈ lvl (j + 1) :=
    levelGroup_anti (letters := letters) (base := chainBase) (pairG gs) (show j + 1 ≤ i by omega) hg
  have h0 : g ∈ lvl j :=
    levelGroup_anti (letters := letters) (base := chainBase) (pairG gs) (show j ≤ j + 1 by omega) h1
  have := (chain_facts'.2.1 j (by rw [chainBase_size]; exact hj3) g h0).2 h1
  rw [chainBase_get j hj3] at this
  exact this

theorem tree_shape {i : ℕ} (hi : i < 3) :
    r32 (TPTS i) 0 = bpt i ∧ 0 < TCNT i ∧ ∀ k < TCNT i, r32 (TPTS i) k < nPts ∧
      r32 (TPOS i) (r32 (TPTS i) k) = k := by
  have hT := chain_facts'.1 i (by rw [chainBase_size]; exact hi)
  have hs := trees_size i hi
  refine ⟨?_, by rw [← hs]; exact hT.size_pos, fun k hk => ⟨?_, ?_⟩⟩
  · have := hT.root
    rw [chainBase_get i hi, ap_pts hi (by rw [← hs]; exact hT.size_pos)] at this
    exact this
  · have := hT.pts_lt k (by rw [hs]; exact hk)
    rwa [ap_pts hi hk] at this
  · have := hT.pos_pts k (by rw [hs]; exact hk)
    rw [ap_pts hi hk] at this
    have hl : r32 (TPTS i) k < nPts := by
      have := hT.pts_lt k (by rw [hs]; exact hk)
      rwa [ap_pts hi hk] at this
    rw [ap_pos hi hl] at this
    exact this

/-- fuelled pointwise evaluation of the path to node `k` of tree `i` (corpus labelling) -/
@[expose] def tevJF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x => if k = 0 then x else LJ (r32 (TLAB i) k) (tevJF i f (r32 (TPAR i) k) x)

theorem tevJF_eq {i : ℕ} (hi : i < 3) :
    ∀ f k : ℕ, k < TCNT i → k ≤ f → ∀ (x : ℕ), x < nPts →
      tevJF i f k x = idx nPts (tauG i k) x := by
  intro f
  induction f with
  | zero =>
    intro k hk hkf x hx
    obtain rfl : k = 0 := by omega
    simp [tevJF, tauG_zero, idx_one]
  | succ f ih =>
    intro k hk hkf x hx
    by_cases hk0 : k = 0
    · subst hk0
      simp [tevJF, tauG_zero, idx_one]
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hl, -⟩ := par_data hi hk hk0'
      have hpk : r32 (TPAR i) k < TCNT i := by omega
      simp only [tevJF, hk0, if_false]
      rw [ih _ hpk (by omega) x hx, tauG_succ hi hk hk0', idx_mul]
      exact (idx_pairG hl (idx_lt _ hx)).symm

/-- fuelled pointwise evaluation of `τ_{i,k}⁻¹` -/
@[expose] def tinvJF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x =>
    if k = 0 then x else tinvJF i f (r32 (TPAR i) k) (LJ (invL (r32 (TLAB i) k)) x)

theorem invL_lt8 {l : ℕ} (hl : l < 8) : invL l < 8 := by
  unfold invL; split_ifs <;> omega

theorem tinvJF_eq {i : ℕ} (hi : i < 3) :
    ∀ f k : ℕ, k < TCNT i → k ≤ f → ∀ (x : ℕ), x < nPts →
      tinvJF i f k x = idx nPts (tauG i k)⁻¹ x := by
  intro f
  induction f with
  | zero =>
    intro k hk hkf x hx
    obtain rfl : k = 0 := by omega
    simp [tinvJF, tauG_zero, idx_one]
  | succ f ih =>
    intro k hk hkf x hx
    by_cases hk0 : k = 0
    · subst hk0
      simp [tinvJF, tauG_zero, idx_one]
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hl, -⟩ := par_data hi hk hk0'
      have hpk : r32 (TPAR i) k < TCNT i := by omega
      have hx' : LJ (invL (r32 (TLAB i) k)) x < nPts := by
        rw [← idx_pairG (invL_lt8 hl) hx]; exact idx_lt _ hx
      simp only [tinvJF, hk0, if_false]
      rw [ih _ hpk (by omega) _ hx', tauG_succ hi hk hk0', _root_.mul_inv_rev, idx_mul, ← pairG_invL]
      exact congrArg _ (idx_pairG (invL_lt8 hl) hx).symm

end CFSG.LeanEval.Ore.ONS
