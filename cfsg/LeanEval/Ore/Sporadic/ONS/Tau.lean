module

public import LeanEval.Ore.Sporadic.ONS.Chain

/-!
# O'Nan on 245520 vectors: Schreier-tree transversals as permutations
-/

public section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Matrix CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CertificateChecks.KernelSpor.ONC CFSG.KS CFSG.KS.TBfs CFSG.KS.PEnum

/-- chain base points (corpus labelling) -/
@[expose] def bpt (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 2 else 4

theorem chainBase_get : ∀ i < 3, chainBase[i]! = bpt i := by decide

theorem mem_lvl_of_fix (g : J) : ∀ i ≤ 3, (∀ j < i, idx nPts g (bpt j) = bpt j) → g ∈ lvl i := by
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

theorem lvl_three : lvl 3 = ⊥ := by
  have h := chain_facts'.2.2 3 (le_of_eq chainBase_size.symm)
  rw [chainBase_size, Finset.Ico_self, Finset.prod_empty] at h
  exact Subgroup.eq_bot_of_card_eq _ h

theorem base_eq_one (g : J) (h : ∀ j < 3, idx nPts g (bpt j) = bpt j) : g = 1 := by
  have := mem_lvl_of_fix g 3 le_rfl h
  rw [lvl_three] at this
  exact this

theorem orbit_mem (g : J) (i : ℕ) (hi : i < 3) (h : ∀ j < i, idx nPts g (bpt j) = bpt j) :
    ∃ k < trees[i]!.pts.size, ap trees[i]!.pts k = idx nPts g (bpt i) := by
  have hg : g ∈ lvl i := mem_lvl_of_fix g i hi.le h
  have hT := chain_facts'.1 i (by rw [chainBase_size]; exact hi)
  have hmem := (hT.mem_orbit_iff (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin nPts))).1
    ⟨⟨g, hg⟩, rfl⟩
  have hb : chainBase[i]! = bpt i := chainBase_get i hi
  obtain ⟨k, hk, hkp⟩ := hmem
  refine ⟨k, hk, ?_⟩
  rw [hkp]
  have : (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin nPts)).val = idx nPts g (bpt i) := by
    rw [smul_val_eq_idx]
    simp only [hb]
  exact this

theorem trees_eq : trees = Array.ofFn (n := 3) (fun i => tbfsRec 245520 (TCNT i.val) (TPTS i.val)
    (TPOS i.val) (TPAR i.val) (TLAB i.val)) := chain_eq.1

theorem trees_pts (i : ℕ) (hi : i < 3) :
    trees[i]!.pts = Array.ofFn (n := TCNT i) (fun k => UInt32.ofNat (r32 (TPTS i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

theorem trees_par (i : ℕ) (hi : i < 3) :
    trees[i]!.par = Array.ofFn (n := TCNT i) (fun k => UInt32.ofNat (r32 (TPAR i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

theorem trees_lab (i : ℕ) (hi : i < 3) :
    trees[i]!.lab = Array.ofFn (n := TCNT i) (fun k => UInt32.ofNat (r32 (TLAB i) k.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

theorem trees_size (i : ℕ) (hi : i < 3) : trees[i]!.pts.size = TCNT i := by
  rw [trees_pts i hi]; simp

theorem trees_pos (i : ℕ) (hi : i < 3) :
    trees[i]!.pos = Array.ofFn (n := 245520) (fun z => UInt32.ofNat (r32 (TPOS i) z.val)) := by
  rw [trees_eq, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  simp only [tbfsRec]

theorem ap_pos {i z : ℕ} (hi : i < 3) (hz : z < 245520) : ap trees[i]!.pos z = r32 (TPOS i) z := by
  rw [trees_pos i hi, ap_ofFn _ hz, toNat_r32]

theorem ap_par {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) : ap trees[i]!.par k = r32 (TPAR i) k := by
  rw [trees_par i hi, ap_ofFn _ hk, toNat_r32]

theorem ap_lab {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) : ap trees[i]!.lab k = r32 (TLAB i) k := by
  rw [trees_lab i hi, ap_ofFn _ hk, toNat_r32]

theorem ap_pts {i k : ℕ} (hi : i < 3) (hk : k < TCNT i) : ap trees[i]!.pts k = r32 (TPTS i) k := by
  rw [trees_pts i hi, ap_ofFn _ hk, toNat_r32]

end CFSG.LeanEval.Ore.ONS
