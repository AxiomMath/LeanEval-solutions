module

public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum
public import LeanEval.Ore.Lie.TwistedE6.G.FourInverters

/-!
# ²E₆(4), node 0: the layer-2 step of the fixed-point-freeness of `z^m * F`

If `F` centralises the layer-2 group `RFil (levelWs0 s) 2` (the highest-root group), then for `3 ∤ m`
the element `z^m * F` satisfies the layer-2 hypothesis of `fpf_of_layers_gen` (with `L = 2`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem zpow_mod3_eq {G : Type*} [Group G] {z : G} (hz3 : z ^ 3 = 1) (n : ℤ) : z ^ n = z ^ (n % 3) := by
  have hn : n = n % 3 + 3 * (n / 3) := by omega
  conv_lhs => rw [hn]
  rw [_root_.zpow_add, _root_.zpow_mul]
  simp [hz3]

/-- **Layer 2.** -/
theorem zF_layer2 (hθ : ∀ c, θ (θ c) = c) (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν)
    (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) (s : ℤ) (F : fixedGroup k θ)
    (hF : ∀ x ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2, F * x = x * F)
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2,
      (z ^ m * F) * y * (z ^ m * F)⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3 := by
  have hz3 : z ^ 3 = 1 := z_pow_three ν hν3 z hz
  -- `n = m % 3 ∈ {1, 2}` and `z^m = z^n`
  obtain ⟨n, hn, hnm⟩ : ∃ n : ℕ, (n = 1 ∨ n = 2) ∧ z ^ m = z ^ n := by
    have h : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by rw [zpow_mod3_eq hz3 m, h]; simp⟩
    · exact ⟨2, Or.inr rfl, by rw [zpow_mod3_eq hz3 m, h]; simp⟩
  have hνn : Units.map (θ : k →* k) (ν ^ n) = ν ^ n := by rw [map_pow, hν]
  have hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → (ν ^ n) ^ l ≠ 1 := by
    intro l h1 h2
    rcases hn with rfl | rfl <;> interval_cases l
    · simpa using hν1
    · simpa using hν2
    · simpa using hν2
    · intro h
      apply hν1
      have h4 : ν ^ (2 * 2) = 1 := by rw [pow_mul]; exact h
      have h5 : ν ^ (2 * 2) = ν := by
        rw [show 2 * 2 = 3 + 1 from rfl, pow_succ, hν3, one_mul]
      rw [← h5]; exact h4
  obtain ⟨zn, hzn, -, -, hnorm⟩ := exists_central0 hθ (ν ^ n) hνn
  have hzzn : z ^ n = zn := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, hz, HL_pow, levList0_pow, hzn]
  intro y hy hc
  have hcomm : (z ^ m * F) * y * (z ^ m * F)⁻¹ * y⁻¹ = zn * y * zn⁻¹ * y⁻¹ := by
    rw [hnm, hzzn]
    have hFy : F * y * F⁻¹ = y := by rw [hF y hy]; group
    calc zn * F * y * (zn * F)⁻¹ * y⁻¹ = zn * (F * y * F⁻¹) * zn⁻¹ * y⁻¹ := by group
      _ = _ := by rw [hFy]
  rw [hcomm] at hc
  exact z_layer_fpf0 hμo hzn hnorm s 2 (by norm_num) y hy hc

end CFSG.LeanEval.Ore.TwistedE6Core
