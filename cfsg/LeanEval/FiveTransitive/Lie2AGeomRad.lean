module

public import LeanEval.FiveTransitive.Lie2AGeomTheta

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- The standard Hermitian form is nondegenerate. -/
theorem herm_nondeg (hσ : ∀ c, σ (σ c) = c) {z : Fin n → K} (h : ∀ v, herm σ z v = 0) :
    z = 0 := by
  funext i
  have := h (Pi.single i 1)
  rw [herm_single_right] at this
  have h0 : σ (z i) = 0 := by simpa using this
  simpa using h0

/-- The radical of the form restricted to `e^⊥` is `Ke`. -/
theorem exists_eq_smul_of_perp (hσ : ∀ c, σ (σ c) = c) {v0 : Fin n → K} (hv0 : herm σ e v0 = 1)
    {u : Fin n → K} (hu : ∀ v ∈ perp σ e, herm σ u v = 0) : ∃ a : K, u = a • e := by
  refine ⟨σ (herm σ u v0), ?_⟩
  have key : ∀ v, herm σ (u - σ (herm σ u v0) • e) v = 0 := by
    intro v
    have hv' : v - herm σ e v • v0 ∈ perp σ e := by
      rw [mem_perp, herm_sub_right, herm_smul_right, hv0, mul_one, sub_self]
    have := hu _ hv'
    rw [herm_sub_right, herm_smul_right] at this
    rw [herm_sub_left, herm_smul_left, hσ]
    linear_combination this
  exact sub_eq_zero.mp (herm_nondeg hσ key)

theorem exists_isCompl_lineP (he : herm σ e e = 0) (he0 : e ≠ 0)
    (hv0 : ∃ v0 : Fin n → K, herm σ e v0 = 1) :
    ∃ q : Submodule K (perp σ e), IsCompl q (lineP σ e) ∧ Module.finrank K q + 2 = n := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lineP σ e)
  refine ⟨q, hq.symm, ?_⟩
  have h1 := Submodule.finrank_add_eq_of_isCompl hq
  have hspan : Submodule.span K {e} ≤ perp σ e := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact mem_perp.mpr he
  have h2 : Module.finrank K (lineP σ e) = 1 := by
    rw [← Submodule.finrank_map_subtype_eq, lineP, Submodule.map_comap_subtype,
      inf_eq_right.mpr hspan, finrank_span_singleton he0]
  have h3 := finrank_perp hv0
  omega

end CFSG.Applications.LeanEval.FiveTransitive
