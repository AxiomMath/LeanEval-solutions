module

public import CFSG.ClassicalGroups.Unitary.Action
public import CFSG.ClassicalGroups.Unitary.Generation

public section

/-! Subgroups of `SU(n,K)` attached to an isotropic vector `e`:
`Zg e ≤ Eg e ≤ Pg e` (root group, unipotent radical, stabiliser of the line `Ke`). -/

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ}

/-- The root group `{x ↦ x + c ⟨e,x⟩ e : c + σ c = 0}`. -/
@[expose] def Zg (σ : K ≃+* K) {n : ℕ} (e : Fin n → K) (he : herm σ e e = 0) : Subgroup (SUid σ n) where
  carrier := {g | ∃ c, c + σ c = 0 ∧ ∀ v, g • v = v + (c * herm σ e v) • e}
  one_mem' := ⟨0, by simp, fun v => by simp⟩
  mul_mem' := by
    rintro g1 g2 ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
    refine ⟨c1 + c2, by rw [map_add]; linear_combination hc1 + hc2, fun v => ?_⟩
    have he1 : g1 • e = e := by rw [h1, he]; simp
    rw [mul_smul, h2, smul_add, smul_comm g1 (c2 * herm σ e v) e, h1, he1]
    module
  inv_mem' := by
    rintro g ⟨c, hc, h⟩
    refine ⟨-c, by rw [map_neg]; linear_combination -hc, fun v => ?_⟩
    have he1 : g • e = e := by rw [h, he]; simp
    have hv : herm σ e (g⁻¹ • v) = herm σ e v := by
      rw [← herm_smul_smul σ g e (g⁻¹ • v), he1, smul_inv_smul]
    have := h (g⁻¹ • v)
    rw [smul_inv_smul, hv] at this
    have h2 : g⁻¹ • v = v - (c * herm σ e v) • e := eq_sub_of_add_eq this.symm
    rw [h2]; module

/-- The unipotent radical of the stabiliser of the isotropic point `Ke`. -/
@[expose] def Eg (σ : K ≃+* K) {n : ℕ} (e : Fin n → K) : Subgroup (SUid σ n) where
  carrier := {g | g • e = e ∧ ∀ v, herm σ e v = 0 → ∃ c : K, g • v = v + c • e}
  one_mem' := ⟨one_smul _ _, fun v _ => ⟨0, by simp⟩⟩
  mul_mem' := by
    rintro g1 g2 ⟨he1, h1⟩ ⟨he2, h2⟩
    refine ⟨by rw [mul_smul, he2, he1], fun v hv => ?_⟩
    obtain ⟨c2, hc2⟩ := h2 v hv
    obtain ⟨c1, hc1⟩ := h1 v hv
    refine ⟨c1 + c2, ?_⟩
    rw [mul_smul, hc2, smul_add, smul_comm g1 c2 e, he1, hc1]
    module
  inv_mem' := by
    rintro g ⟨he1, h1⟩
    have he2 : g⁻¹ • e = e := by rw [inv_smul_eq_iff, he1]
    refine ⟨he2, fun v hv => ?_⟩
    have hv' : herm σ e (g⁻¹ • v) = 0 := by
      rw [← herm_smul_smul σ g e (g⁻¹ • v), he1, smul_inv_smul]; exact hv
    obtain ⟨c, hc⟩ := h1 _ hv'
    rw [smul_inv_smul] at hc
    refine ⟨-c, ?_⟩
    have h3 : g⁻¹ • v = v - c • e := eq_sub_of_add_eq hc.symm
    rw [h3]; module

end CFSG.Applications.LeanEval.FiveTransitive
