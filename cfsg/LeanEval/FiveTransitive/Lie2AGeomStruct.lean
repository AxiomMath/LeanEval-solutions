module

public import LeanEval.FiveTransitive.Lie2AGeomComm

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- Every element of the unipotent radical is an Eichler transformation, with
`y = g v₀ - v₀` for any `v₀` with `⟨e, v₀⟩ = 1`. -/
theorem Eg_eq_eichler (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0)
    {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) {g : SUid σ n} (hg : g ∈ Eg σ e) :
    ∃ (hey : herm σ e (g • v0 - v0) = 0) (hc : herm σ (g • v0 - v0) v0 +
      σ (herm σ (g • v0 - v0) v0) = -herm σ (g • v0 - v0) (g • v0 - v0)),
      g = eichler hσ he hey hc := by
  obtain ⟨hge, hg'⟩ := mem_Eg.mp hg
  set y := g • v0 - v0 with hy
  have hey : herm σ e y = 0 := by
    rw [hy, herm_sub_right, ← herm_smul_smul σ g e v0, hge, sub_self]
  have hye : herm σ y e = 0 := herm_eq_zero_comm σ hσ hey
  have hgv : g • v0 = v0 + y := by rw [hy]; abel
  have hc : herm σ y v0 + σ (herm σ y v0) = -herm σ y y := by
    have := herm_smul_smul σ g v0 v0
    rw [hgv] at this
    simp only [herm_add_left, herm_add_right] at this
    rw [herm_conj σ hσ y v0] at this
    linear_combination this
  refine ⟨hey, hc, ?_⟩
  apply ext_smul
  intro x
  rw [eichler_smul]
  set a := herm σ e x with ha
  set x' := x - a • v0 with hx'
  have hex' : herm σ e x' = 0 := by
    rw [hx', herm_sub_right, herm_smul_right, hv0, mul_one, ← ha, sub_self]
  obtain ⟨d, hd⟩ := hg' x' hex'
  have hxx : x = a • v0 + x' := by rw [hx']; abel
  have hyx : herm σ y x = a * herm σ y v0 + herm σ y x' := by
    conv_lhs => rw [hxx]
    rw [herm_add_right, herm_smul_right]
  have hdd : d = -herm σ y x' := by
    have := herm_smul_smul σ g v0 x'
    rw [hgv, hd] at this
    simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right] at this
    have h1 : herm σ v0 e = 1 := by rw [herm_conj σ hσ e v0, hv0, map_one]
    rw [hye, h1] at this
    linear_combination this
  conv_lhs => rw [hxx]
  rw [smul_add, smul_comm g a v0, hgv, hd, hdd]
  rw [hyx]
  conv_rhs => rw [hxx]
  clear_value y
  module

end CFSG.Applications.LeanEval.FiveTransitive
