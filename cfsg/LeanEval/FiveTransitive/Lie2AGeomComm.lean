module

public import LeanEval.FiveTransitive.Lie2AGeomBasic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- An element of `SU` moving every vector by a multiple of `e` lies in the root group. -/
theorem mem_Zg_of_forall (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {g : SUid σ n} (h : ∀ v, ∃ c : K, g • v = v + c • e) : g ∈ Zg σ e he := by
  choose ℓ hℓ using h
  obtain ⟨v0, -, hv0⟩ := exists_partner hσ he0 he
  have hee : herm σ e e = 0 := he
  have key : ∀ v w, ℓ w * σ (herm σ e v) + σ (ℓ v) * herm σ e w = 0 := by
    intro v w
    have := herm_smul_smul σ g v w
    rw [hℓ v, hℓ w] at this
    simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, hee] at this
    rw [herm_conj σ hσ.invol e v] at this
    linear_combination this
  have h1 : ∀ w, ℓ w = ℓ v0 * herm σ e w := by
    intro w
    have := key v0 w
    rw [hv0, map_one] at this
    have h2 := key v0 v0
    rw [hv0, map_one] at h2
    have h3 : σ (ℓ v0) = -ℓ v0 := by linear_combination h2
    rw [h3] at this
    linear_combination this
  refine mem_Zg.mpr ⟨ℓ v0, ?_, fun v => ?_⟩
  · have h2 := key v0 v0
    rw [hv0, map_one] at h2
    linear_combination h2
  · rw [hℓ v, h1 v]

/-- Commutators of the unipotent radical lie in the root group. -/
theorem comm_mem_Zg (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {a b : SUid σ n} (ha : a ∈ Eg σ e) (hb : b ∈ Eg σ e) :
    a * b * a⁻¹ * b⁻¹ ∈ Zg σ e he := by
  obtain ⟨hae, ha'⟩ := mem_Eg.mp ha
  obtain ⟨hbe, hb'⟩ := mem_Eg.mp hb
  -- `g v - v` is orthogonal to `e`
  have perp : ∀ g : SUid σ n, g • e = e → ∀ v, herm σ e (g • v - v) = 0 := by
    intro g hg v
    rw [herm_sub_right, ← herm_smul_smul σ g e v, hg, sub_self]
  have key : ∀ x y : SUid σ n, x ∈ Eg σ e → y ∈ Eg σ e → ∀ v,
      ∃ c : K, x • (y • v) = y • (x • v) + c • e := by
    intro x y hx hy v
    obtain ⟨hxe, hx'⟩ := mem_Eg.mp hx
    obtain ⟨hye, hy'⟩ := mem_Eg.mp hy
    obtain ⟨c1, h1⟩ := hx' (y • v - v) (by
      rw [perp y hye v])
    obtain ⟨c2, h2⟩ := hy' (x • v - v) (by rw [perp x hxe v])
    refine ⟨c1 - c2, ?_⟩
    have e1 : x • (y • v) = x • v + x • (y • v - v) := by rw [smul_sub]; abel
    have e2 : y • (x • v) = y • v + y • (x • v - v) := by rw [smul_sub]; abel
    rw [e1, e2, h1, h2, sub_smul]
    abel
  refine mem_Zg_of_forall hσ he he0 (fun v => ?_)
  obtain ⟨c, hc⟩ := key a b ha hb (a⁻¹ • b⁻¹ • v)
  refine ⟨c, ?_⟩
  have : b • (a • (a⁻¹ • b⁻¹ • v)) = v := by rw [smul_inv_smul, smul_inv_smul]
  rw [mul_smul, mul_smul, mul_smul, hc, this]

/-- The unipotent radical centralises the root group. -/
theorem Eg_comm_Zg (he : herm σ e e = 0) {g t : SUid σ n} (hg : g ∈ Eg σ e) (ht : t ∈ Zg σ e he) :
    g * t * g⁻¹ = t := by
  obtain ⟨c, hc, h⟩ := mem_Zg.mp ht
  apply ext_smul
  intro v
  rw [conj_smul_of_tv g t h v, (mem_Eg.mp hg).1, h]

end CFSG.Applications.LeanEval.FiveTransitive
