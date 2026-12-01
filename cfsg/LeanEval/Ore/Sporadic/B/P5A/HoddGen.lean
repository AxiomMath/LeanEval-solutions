module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Elements of `⟨t⟩ ⊔ E` when `t` commutes with `E`
-/

public section

namespace CFSG.LeanEval.Ore.P5A

theorem decomp_zpowers_sup {G : Type*} [Group G] [Finite G] (t : G) (E : Subgroup G)
    (hc : ∀ k ∈ E, t * k = k * t) {g : G} (hg : g ∈ Subgroup.zpowers t ⊔ E) :
    ∃ (i : ℕ) (k : G), k ∈ E ∧ g = t ^ i * k := by
  have hcomm : ∀ y ∈ Subgroup.zpowers t, ∀ k ∈ E, y * k = k * y := by
    intro y hy k hk
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (Commute.zpow_left (show Commute t k from hc k hk) m)
  let S : Subgroup G :=
    { carrier := {x | ∃ y ∈ Subgroup.zpowers t, ∃ k ∈ E, x = y * k}
      one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨y1, hy1, k1, hk1, rfl⟩ ⟨y2, hy2, k2, hk2, rfl⟩
        refine ⟨y1 * y2, Subgroup.mul_mem _ hy1 hy2, k1 * k2, Subgroup.mul_mem _ hk1 hk2, ?_⟩
        have := hcomm y2 hy2 k1 hk1
        calc y1 * k1 * (y2 * k2) = y1 * (k1 * y2) * k2 := by group
          _ = y1 * (y2 * k1) * k2 := by rw [← this]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨y, hy, k, hk, rfl⟩
        refine ⟨y⁻¹, Subgroup.inv_mem _ hy, k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
        have := hcomm y hy k hk
        calc (y * k)⁻¹ = (k * y)⁻¹ := by rw [this]
          _ = y⁻¹ * k⁻¹ := by group }
  have hK : Subgroup.zpowers t ⊔ E ≤ S := by
    refine sup_le (fun y hy => ⟨y, hy, 1, Subgroup.one_mem _, by simp⟩) ?_
    intro k hk
    exact ⟨1, Subgroup.one_mem _, k, hk, by simp⟩
  obtain ⟨y, hy, k, hk, rfl⟩ := hK hg
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).mpr hy
  exact ⟨i, k, hk, by rw [← hi]⟩

end CFSG.LeanEval.Ore.P5A
