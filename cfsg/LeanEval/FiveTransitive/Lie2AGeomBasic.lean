module

public import LeanEval.FiveTransitive.Lie2AGeomDefs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- The stabiliser of the line `Ke`. -/
@[expose] def Pg (σ : K ≃+* K) {n : ℕ} (e : Fin n → K) (he0 : e ≠ 0) : Subgroup (SUid σ n) where
  carrier := {g | ∃ c : K, g • e = c • e}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g1 g2 ⟨c1, h1⟩ ⟨c2, h2⟩
    refine ⟨c1 * c2, ?_⟩
    rw [mul_smul, h2, smul_comm g1 c2 e, h1, smul_smul, mul_comm]
  inv_mem' := by
    rintro g ⟨c, h⟩
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, smul_eq_zero_iff_eq] at h
      exact he0 h
    refine ⟨c⁻¹, ?_⟩
    rw [inv_smul_eq_iff, smul_comm g, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem mem_Zg {he : herm σ e e = 0} {g : SUid σ n} :
    g ∈ Zg σ e he ↔ ∃ c, c + σ c = 0 ∧ ∀ v, g • v = v + (c * herm σ e v) • e := Iff.rfl

theorem mem_Eg {g : SUid σ n} :
    g ∈ Eg σ e ↔ g • e = e ∧ ∀ v, herm σ e v = 0 → ∃ c : K, g • v = v + c • e := Iff.rfl

theorem mem_Pg {he0 : e ≠ 0} {g : SUid σ n} : g ∈ Pg σ e he0 ↔ ∃ c : K, g • e = c • e := Iff.rfl

theorem Zg_le_Eg (he : herm σ e e = 0) : Zg σ e he ≤ Eg σ e := by
  intro g hg
  obtain ⟨c, hc, h⟩ := mem_Zg.mp hg
  have he1 : g • e = e := by rw [h, he]; simp
  refine mem_Eg.mpr ⟨he1, fun v hv => ⟨c * herm σ e v, ?_⟩⟩
  rw [h]

theorem Eg_le_Pg (he0 : e ≠ 0) : Eg σ e ≤ Pg σ e he0 := fun g hg => mem_Pg.mpr ⟨1, by rw [(mem_Eg.mp hg).1, one_smul]⟩

/-- Conjugating a root element by an element of the line stabiliser stays in the root group. -/
theorem Zg_conj_mem (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {g : SUid σ n} (hg : g ∈ Pg σ e he0) {t : SUid σ n} (ht : t ∈ Zg σ e he) :
    g * t * g⁻¹ ∈ Zg σ e he := by
  obtain ⟨μ, hμ⟩ := mem_Pg.mp hg
  obtain ⟨c, hc, h⟩ := mem_Zg.mp ht
  refine mem_Zg.mpr ⟨c * (σ μ * μ), ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, hσ]
    linear_combination (σ μ * μ) * hc
  · rw [conj_smul_of_tv g t h v, hμ, herm_smul_left, smul_smul]
    module

end CFSG.Applications.LeanEval.FiveTransitive
