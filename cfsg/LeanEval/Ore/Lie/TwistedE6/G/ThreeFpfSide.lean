module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfLayer
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum

/-!
# ²E₆(3), node 1: fixed-point-freeness on a radical from the three layer statements (T3-F)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6G
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- one radical side: layer hypotheses at levels `1`, `2`, `3` give fixed-point-freeness. -/
theorem fpf_side3 (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ)
    (hF : ∃ h : RadFiltN (Lmax (nf 1)) (Datum.RFil (twistedDatum k θ) w 1) (LeviN k θ (nf 1) hθ),
      ∀ m : ℕ, h.F m = Datum.RFil (twistedDatum k θ) w m)
    (f : fixedGroup k θ) (hf : f ∈ LeviN k θ (nf 1) hθ)
    (hs1 : ∀ α ∈ (twistedDatum k θ).roots, w α = 1 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w 1,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) w (1 + 1))
    (hs2 : ∀ α ∈ (twistedDatum k θ).roots, w α = 2 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w 2,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) w (2 + 1))
    (hs3 : ∀ α ∈ (twistedDatum k θ).roots, w α = 3 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w 3,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) w (3 + 1)) :
    ∀ z ∈ Datum.RFil (twistedDatum k θ) w 1, f * z = z * f → z = 1 := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨h, hFe⟩ := hF
  have hgF : ∀ m : ℤ, 1 ≤ m → ∀ n ∈ Datum.RFil (twistedDatum k θ) w m,
      f * n * f⁻¹ ∈ Datum.RFil (twistedDatum k θ) w m := by
    intro m hm n hn
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have hN := h.norm m' (by omega) hf
    rw [hFe] at hN
    exact (Subgroup.mem_normalizer_iff.1 hN n).1 hn
  have hcomm := datum_comm_tw hθ w
  have hlay : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ y ∈ Datum.RFil (twistedDatum k θ) w (m : ℤ),
      f * y * f⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) w ((m + 1 : ℕ) : ℤ) →
      y ∈ Datum.RFil (twistedDatum k θ) w ((m + 1 : ℕ) : ℤ) := by
    intro m hm1 hm2
    interval_cases m
    · exact Datum.datum_layer' (twistedDatum k θ) w hcomm 1 le_rfl f hgF hs1
    · exact Datum.datum_layer' (twistedDatum k θ) w hcomm 2 (by norm_num) f hgF hs2
    · exact Datum.datum_layer' (twistedDatum k θ) w hcomm 3 (by norm_num) f hgF hs3
  have hlast : Datum.RFil (twistedDatum k θ) w ((Lmax (nf 1) + 1 : ℕ) : ℤ) = ⊥ := by
    rw [← hFe]; exact h.last
  exact fpf_of_layers_gen (Lmax (nf 1)) (fun m => Datum.RFil (twistedDatum k θ) w (m : ℤ)) hlast f
    (fun m hm1 hm2 => hlay m hm1 (by simpa [show Lmax (nf 1) = 3 from rfl] using hm2)) |> fun H z hz => H z (by simpa using hz)


end CFSG.LeanEval.Ore.TwistedE6Core
