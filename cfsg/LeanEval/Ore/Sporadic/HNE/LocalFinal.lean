module

public import LeanEval.Ore.Sporadic.HNE.Chain2
public import LeanEval.Ore.Sporadic.HNE.ZCentD

set_option maxRecDepth 100000

/-!
# `C(2B)`: `E = C_J(z)`, `ρ` injective with image `Gp`, centralisers computed in `Gp`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier

theorem Gp4_le_range : Gp4 ≤ rho4.range := by
  unfold Gp4
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with h | h
  · rw [h]; exact ⟨g0, rfl⟩
  · rw [Set.mem_singleton_iff] at h
    rw [h]; exact ⟨g1, rfl⟩

theorem range_ge : 3686400 ≤ Nat.card rho4.range :=
  le_trans card_Gp4_ge (Subgroup.card_le_of_le Gp4_le_range)

theorem E4_eq_cent_inj :
    E4 = Subgroup.centralizer ({zJ} : Set JH) ∧ Function.Injective rho4 :=
  E_eq_cent E4_le_cent rho4 card_cent_zJ (by norm_num) range_ge

theorem card_E4 : Nat.card E4 = 3686400 := by
  rw [E4_eq_cent_inj.1]; exact card_cent_zJ

theorem card_range_le : Nat.card rho4.range ≤ 3686400 := by
  rw [← card_E4]
  exact Nat.card_le_card_of_surjective _ rho4.rangeRestrict_surjective

theorem range_eq_Gp : rho4.range = Gp4 :=
  (Subgroup.eq_of_le_of_card_ge Gp4_le_range
    (le_trans card_range_le card_Gp4_ge)).symm

theorem hle4 : Nat.card Gp4 ≤ prodC (treeD LTab ParT LabT).cnt 0 3 := by
  rw [prodC4, ← range_eq_Gp]; exact card_range_le

/-- the chain facts of `Gp` -/
theorem chain4 :
    (∀ i < 3, ∀ x ∈ Gp4, (∀ j < i, app x j = j) →
      ∃ k < (treeD LTab ParT LabT).cnt i,
        (∀ j < i, app ((treeD LTab ParT LabT).tau Gp4 i k) j = j) ∧
          app ((treeD LTab ParT LabT).tau Gp4 i k) i = app x i) ∧
    (∀ x ∈ Gp4, (∀ j < 3, app x j = j) → x = 1) ∧
    Nat.card Gp4 = prodC (treeD LTab ParT LabT).cnt 0 3 :=
  trees_chain _ treeFacts (by norm_num) fixC4 (posF PosT) posC4 hle4

theorem rho4_mem (r : E4) : rho4 r ∈ Gp4 := range_eq_Gp ▸ ⟨r, rfl⟩

/-- **Power trick for `C(2B)`**: for `r ∈ E` with `z ∈ <r>`, the centraliser of `r` in `JH` has the
order of the centraliser of `ρ r` in the permutation group `Gp`. -/
theorem card_cent_Gp4 (r : E4) (hz : zJ ∈ Subgroup.zpowers (r : JH)) :
    Nat.card (Subgroup.centralizer ({(r : JH)} : Set JH)) =
      Nat.card (Subgroup.centralizer ({(⟨rho4 r, rho4_mem r⟩ : Gp4)} : Set Gp4)) := by
  have h := card_cent_range E4_eq_cent_inj.1 rho4 E4_eq_cent_inj.2 r hz
  rw [h]
  have h2 := card_cent_equiv (MulEquiv.subgroupCongr range_eq_Gp)
    (⟨rho4 r, r, rfl⟩ : rho4.range)
  exact h2

end CFSG.LeanEval.Ore.HNE
