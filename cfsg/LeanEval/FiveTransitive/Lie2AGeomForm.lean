module

public import LeanEval.FiveTransitive.Lie2AGeomFunc
public import LeanEval.FiveTransitive.Lie2AIsoBound

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- The skew pairing `κ(y, y') = ⟨y', y⟩ - ⟨y, y'⟩` with values in the trace-zero elements. -/
@[expose] def kap (σ : K ≃+* K) (y y' : Fin n → K) : K := herm σ y' y - herm σ y y'

theorem kap_add_left (y1 y2 y' : Fin n → K) : kap σ (y1 + y2) y' = kap σ y1 y' + kap σ y2 y' := by
  simp only [kap, herm_add_left, herm_add_right]; ring

theorem kap_add_right (y y1 y2 : Fin n → K) : kap σ y (y1 + y2) = kap σ y y1 + kap σ y y2 := by
  simp only [kap, herm_add_left, herm_add_right]; ring

theorem kap_neg (hσ : ∀ c, σ (σ c) = c) (y y' : Fin n → K) : kap σ y' y = -kap σ y y' := by
  simp only [kap]; ring

theorem kap_trace (hσ : ∀ c, σ (σ c) = c) (y y' : Fin n → K) :
    kap σ y y' + σ (kap σ y y') = 0 := by
  simp only [kap, map_sub]
  rw [herm_conj σ hσ y y', herm_conj σ hσ y' y, hσ]
  ring

theorem kap_shift (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) {u u' : Fin n → K} (hu : herm σ e u = 0)
    (hu' : herm σ e u' = 0) (a b : K) : kap σ (u + a • e) (u' + b • e) = kap σ u u' := by
  have hue : herm σ u e = 0 := herm_eq_zero_comm σ hσ hu
  have hue' : herm σ u' e = 0 := herm_eq_zero_comm σ hσ hu'
  simp only [kap, herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, hu, hu', hue,
    hue', he]
  ring

/-- The commutator of two elements of the unipotent radical is the root element with parameter
`κ(g v₀ - v₀, h v₀ - v₀)`. -/
theorem comm_eq_tv (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) {v0 : Fin n → K}
    (hv0 : herm σ e v0 = 1) {g h : SUid σ n} (hg : g ∈ Eg σ e) (hh : h ∈ Eg σ e) :
    Zpar σ e (g * h * g⁻¹ * h⁻¹) (kap σ (g • v0 - v0) (h • v0 - v0)) := by
  obtain ⟨hey, hc, hgeq⟩ := Eg_eq_eichler hσ.invol he hv0 hg
  obtain ⟨hey', hc', hheq⟩ := Eg_eq_eichler hσ.invol he hv0 hh
  have ht := kap_trace hσ.invol (g • v0 - v0) (h • v0 - v0)
  have hmul := eichler_mul_eichler hσ.invol he hey hey' hc hc' ht
  rw [← hgeq, ← hheq] at hmul
  have : g * h * g⁻¹ * h⁻¹ = tv hσ.invol he ht := by
    rw [hmul]; group
    rfl
  rw [this]
  intro v
  exact tv_smul hσ.invol he ht v

end CFSG.Applications.LeanEval.FiveTransitive
