module

public import LeanEval.Ore.Lie.ExcResidue.BitLevels
public import CFSG.LieType.Chevalley.GraphFixedOrbitCollection
public import CFSG.LieType.Chevalley.GraphFixedSimpleComplement

/-!
# Level uniqueness: `Sp m ∩ {U - 1 raises ≥ m+1} ≤ Sp (m+1)` (positive side, `s = 1`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

theorem phiS_one (γ : Fin τ.rank → ℤ) : phiS τ 1 γ = (height γ : ℝ) := by
  rw [phiS_apply]; simp

theorem height_nsmul_add' (a b : ℕ) (α β : Fin τ.rank → ℤ) :
    height (a • α + b • β) = a * height α + b * height β := by
  simp [height, Finset.sum_add_distrib, Finset.mul_sum]

theorem sp_succ {m : ℕ} (hm : 1 ≤ m) {U : ModGL τ K} (hU : U ∈ Sp τ K 1 m)
    (hraise : LabelRaises (gradeBy (phiS τ 1)) ((m + 1 : ℕ) : ℝ)
      ((U : Module.End K (RootModule τ K)) - 1)) : U ∈ Sp τ K 1 (m + 1) := by
  classical
  set S : Set (Fin τ.rank → ℤ) := {γ | IsRoot τ γ ∧ (m : ℝ) ≤ phiS τ 1 γ} with hSdef
  have hfin : S.Finite := (finite_setOf_isRoot τ).subset fun γ hγ => hγ.1
  have hS : ∀ α ∈ S, IsRoot τ α ∧ 0 < height α := by
    intro α hα
    refine ⟨hα.1, ?_⟩
    have := hα.2
    rw [phiS_one] at this
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) < (height α : ℝ) := by linarith
    exact_mod_cast this
  have hclosed : ∀ α ∈ S, ∀ β ∈ S, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IsRoot τ (a • α + b • β) →
      a • α + b • β ∈ S := by
    intro α hα β hβ a b ha hb hr
    refine ⟨hr, ?_⟩
    rw [phiS_one, height_nsmul_add']
    have h1 := hα.2; have h2 := hβ.2
    rw [phiS_one] at h1 h2
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith
  obtain ⟨l, hnd, hmem⟩ := exists_list_of_finite hfin
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq K hS hclosed hnd hmem hU
  have hlS : ∀ α ∈ l, IsRoot τ α ∧ (m : ℝ) ≤ phiS τ 1 α := fun α hα => (hmem α).1 hα
  have hc0 : ∀ α ∈ l, (m + 1 : ℕ) > 0 → ¬ ((m + 1 : ℕ) : ℝ) ≤ phiS τ 1 α → c α = 0 := by
    intro α hα _ hlt
    have hα' := hlS α hα
    have hφ : phiS τ 1 α = m := by
      rw [phiS_one] at hα'
      have hlt' : (height α : ℝ) < m + 1 := by rw [phiS_one] at hlt; push_cast at hlt; linarith
      have : (m : ℤ) ≤ height α := by exact_mod_cast hα'.2
      have : height α < (m : ℤ) + 1 := by exact_mod_cast hlt'
      rw [phiS_one]; exact_mod_cast (by omega : height α = m)
    obtain ⟨a, b, hab⟩ := pinnedE_ne_zero (τ := τ) (K := K) α
    have hsup : labelWt τ a = labelWt τ b + α := pinnedE_entry hα'.1 hab
    have hw : wl τ 1 a = wl τ 1 b + m := by
      have := wl_eq_of_labelWt (s := 1) trivial hsup
      rw [this, hφ]
    have hne := ne_of_wl hm hw
    have hzero : ent U a b = 0 := by
      rw [← ent_sub_one hne]
      exact hraise.apply_eq_zero_of_lt a b (by unfold wl at hw; push_cast; linarith)
    have hent := ent_prodE (s := 1) hm l hnd hlS c hw
    rw [show labelWt τ a - labelWt τ b = α by rw [hsup]; abel] at hent
    have hprod : prodE τ K l c = U := hc
    rw [hprod, hzero, if_pos hα] at hent
    exact (mul_eq_zero.1 hent.symm).resolve_right hab
  have hfil := prodE_filter (fun α => ((m + 1 : ℕ) : ℝ) ≤ phiS τ 1 α) c l
    (fun α hα hn => hc0 α hα (Nat.succ_pos m) hn)
  have hprod : prodE τ K l c = U := hc
  rw [← hprod, hfil]
  refine prodE_mem_Sp (m + 1) _ ?_ c
  intro α hα
  rw [List.mem_filter] at hα
  exact ⟨(hlS α hα.1).1, by simpa using hα.2⟩

end CFSG.LeanEval.Ore.ExcResidue
