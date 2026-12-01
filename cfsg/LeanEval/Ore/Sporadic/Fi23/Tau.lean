module

public import LeanEval.Ore.Sporadic.Fi23.Chain

/-!
# Fi23: transversals along the Schreier trees, as permutations of `Fin 31671`

`tauP i k = ρ (τ_{i,k})` where `τ_{i,0} = 1` and `τ_{i,k} = letter(LAB i k) * τ_{i,PAR i k}`.
Everything is stated with the kernel tables `LL`, `PTSJ`, `PARJ`, `LABJ`, `CNT`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The transversal element `tauG i k` lies in the `i`-th stabiliser level. -/
theorem tauG_mem {i k : ℕ} (hi : i < 6) (hk : k < CNT i) : tauG i k ∈ lvl i := by
  have := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).treeG_mem
    (k := k) (by rw [trees_size i hi]; exact hk)
  exact this

/-- The transversal element `tauG i k` sends the base point `i` to the `k`-th tree point `r32 (PTSJ i) k`. -/
theorem tauG_base {i k : ℕ} (hi : i < 6) (hk : k < CNT i) :
    idx 31671 (tauG i k) i = r32 (PTSJ i) k := by
  have h := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).elt k
    (by rw [trees_size i hi]; exact hk)
  rw [chainBase_get i hi, ap_pts hi hk] at h
  exact h

/-- For `k > 0` the parent index is smaller than `k`, the letter index is below `24`, and the letter lies in the `i`-th stabiliser level. -/
theorem par_data {i k : ℕ} (hi : i < 6) (hk : k < CNT i) (hk0 : 0 < k) :
    r32 (PARJ i) k < k ∧ r32 (LABJ i) k < 24 ∧ pairG gs (r32 (LABJ i) k) ∈ lvl i := by
  have h := (chain_facts'.1 i (by rw [chainBase_size]; exact hi)).par k
    (by rw [trees_size i hi]; exact hk) hk0
  rw [ap_par hi hk, ap_lab hi hk] at h
  refine ⟨h.1, ?_, lG_mem h.2⟩
  have := levelLetters_lt h.2
  rw [letters_size, chainWords_size] at this
  omega

/-- For `k > 0`, `tauG i k` is the tree letter times `tauG i` of the parent. -/
theorem tauG_succ {i k : ℕ} (hi : i < 6) (hk : k < CNT i) (hk0 : 0 < k) :
    tauG i k = pairG gs (r32 (LABJ i) k) * tauG i (r32 (PARJ i) k) := by
  have hp := (par_data hi hk hk0).1
  unfold tauG
  rw [treeG.eq_def, dif_pos ⟨hk0, by rw [ap_par hi hk]; exact hp⟩, ap_par hi hk, ap_lab hi hk]

/-- The permutation image `ρ (tauG i k)` of the transversal element. -/
@[expose] noncomputable def tauP (i k : ℕ) : Perm (Fin 31671) := ρ (tauG i k)

/-- The transversal permutation `tauP i k` lies in `Gp`. -/
theorem tauP_mem {i k : ℕ} (hi : i < 6) (hk : k < CNT i) : tauP i k ∈ Gp := ρ_mem_Gp _

/-- `tauP i 0` is the identity. -/
theorem tauP_zero (i : ℕ) : tauP i 0 = 1 := by unfold tauP; rw [tauG_zero, map_one]

/-- `τ_{i,k}` fixes the base points `< i`. -/
theorem tauP_fix {i k : ℕ} (hi : i < 6) (hk : k < CNT i) {j : ℕ} (hj : j < i) (hj' : j < 31671) :
    (tauP i k ⟨j, hj'⟩).val = j := by
  unfold tauP
  rw [ρ_val]
  exact lvl_fix (by omega) (tauG_mem hi hk) hj

/-- `τ_{i,k}` sends the base point `i` to the `k`-th point of tree `i`. -/
theorem tauP_base {i k : ℕ} (hi : i < 6) (hk : k < CNT i) :
    (tauP i k ⟨i, by omega⟩).val = r32 (PTSJ i) k := by
  unfold tauP
  rw [ρ_val]
  exact tauG_base hi hk

/-- `tauP i k` equals `ρ (tauG i k)`. -/
theorem tauP_eq (i k : ℕ) : tauP i k = ρ (tauG i k) := rfl

/-- Path recursion as a product of permutations. -/
theorem tauP_succ_mul {i k : ℕ} (hi : i < 6) (hk : k < CNT i) (hk0 : 0 < k) :
    tauP i k = ρ (pairG gs (r32 (LABJ i) k)) * tauP i (r32 (PARJ i) k) := by
  unfold tauP; rw [tauG_succ hi hk hk0, map_mul]

/-- Path recursion, pointwise. -/
theorem tauP_succ {i k : ℕ} (hi : i < 6) (hk : k < CNT i) (hk0 : 0 < k) (x : Fin 31671) :
    (tauP i k x).val =
      LL (r32 (LABJ i) k) (tauP i (r32 (PARJ i) k) x).val := by
  have hl := (par_data hi hk hk0).2.1
  unfold tauP
  rw [tauG_succ hi hk hk0, map_mul, Perm.mul_apply]
  have := rho_letter hl _ (ρ (tauG i (r32 (PARJ i) k)) x).isLt
  simpa using this

/-- Letters along tree `i` fix the base points `< i`. -/
theorem letter_fix {i k : ℕ} (hi : i < 6) (hk : k < CNT i) (hk0 : 0 < k) {j : ℕ} (hj : j < i) :
    LL (r32 (LABJ i) k) j = j := by
  have hl := par_data hi hk hk0
  have h := lvl_fix (by omega) hl.2.2 hj
  have h2 := rho_letter hl.2.1 j (by omega)
  rw [← h2, ρ_val, h]

/-- Tree shape facts. -/
theorem tree_shape {i : ℕ} (hi : i < 6) :
    r32 (PTSJ i) 0 = i ∧ 0 < CNT i ∧ ∀ k < CNT i, r32 (PTSJ i) k < 31671 ∧
      r32 (POSJ i) (r32 (PTSJ i) k) = k := by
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
    have hl : r32 (PTSJ i) k < 31671 := by
      have := hT.pts_lt k (by rw [hs]; exact hk)
      rwa [ap_pts hi hk] at this
    rw [ap_pos hi hl] at this
    exact this

end CFSG.LeanEval.Ore.Fi23S
