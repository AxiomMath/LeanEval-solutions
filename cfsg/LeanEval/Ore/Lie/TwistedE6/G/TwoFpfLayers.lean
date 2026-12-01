module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfLayer
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfF
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum

/-!
# ²E₆(2): fixed-point-freeness of `f` on the node-3 radicals from the layer hypotheses (T2-F split)

`two_fpf_of_hsurj`: given for each of `wtN (nf 3)` and `-wtN (nf 3)` and each level `L = 1, 2` the
statement that `x ↦ [f, y]` hits every root-group element modulo the next layer, `f` centralises
no nontrivial element of `RadN (nf 3) 1` or `NegRadN (nf 3) 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6G
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- one radical side: layer hypotheses at levels `1` and `2` give fixed-point-freeness. -/
theorem fpf_side (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ)
    (hF : ∃ h : RadFiltN (Lmax (nf 3)) (Datum.RFil (twistedDatum k θ) w 1) (LeviN k θ (nf 3) hθ),
      ∀ m : ℕ, h.F m = Datum.RFil (twistedDatum k θ) w m)
    (f : fixedGroup k θ) (hf : f ∈ LeviN k θ (nf 3) hθ)
    (hs1 : ∀ α ∈ (twistedDatum k θ).roots, w α = 1 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w 1,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) w (1 + 1))
    (hs2 : ∀ α ∈ (twistedDatum k θ).roots, w α = 2 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w 2,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) w (2 + 1)) :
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
  have hlay : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ y ∈ Datum.RFil (twistedDatum k θ) w (m : ℤ),
      f * y * f⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) w ((m + 1 : ℕ) : ℤ) →
      y ∈ Datum.RFil (twistedDatum k θ) w ((m + 1 : ℕ) : ℤ) := by
    intro m hm1 hm2
    interval_cases m
    · exact Datum.datum_layer' (twistedDatum k θ) w hcomm 1 le_rfl f hgF hs1
    · exact Datum.datum_layer' (twistedDatum k θ) w hcomm 2 (by norm_num) f hgF hs2
  have hlast : Datum.RFil (twistedDatum k θ) w ((Lmax (nf 3) + 1 : ℕ) : ℤ) = ⊥ := by
    rw [← hFe]; exact h.last
  exact fpf_of_layers_gen (Lmax (nf 3)) (fun m => Datum.RFil (twistedDatum k θ) w (m : ℤ)) hlast f
    (fun m hm1 hm2 => hlay m hm1 (by simpa [show Lmax (nf 3) = 2 from rfl] using hm2)) |> fun H z hz => H z (by simpa using hz)

theorem G1two_le_leviN (hθ : ∀ c, θ (θ c) = c) : G1two k θ ≤ LeviN k θ (nf 3) hθ :=
  sup_le (G1N_le_leviN hθ (nf 3))
    (le_trans (le_iSup (fun j => hHat k θ j) (nf 2)) le_sup_right)

open CFSG.LeanEval.Ore.TwoFpf in
include hθ in
/-- **`two_fpf` from the four layer statements.** -/
theorem two_fpf_of_hsurj (E : Emb k) (hFr : ∀ c, θ c = c ^ 2) (f : fixedGroup k θ)
    (hf : f ∈ G1two k θ)
    (hs1p : ∀ α ∈ (twistedDatum k θ).roots, wtN (nf 3) α = 1 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) (wtN (nf 3)) 1,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) (wtN (nf 3)) (1 + 1))
    (hs2p : ∀ α ∈ (twistedDatum k θ).roots, wtN (nf 3) α = 2 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) (wtN (nf 3)) 2,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) (wtN (nf 3)) (2 + 1))
    (hs1n : ∀ α ∈ (twistedDatum k θ).roots, (-wtN (nf 3)) α = 1 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) (-wtN (nf 3)) 1,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) (-wtN (nf 3)) (1 + 1))
    (hs2n : ∀ α ∈ (twistedDatum k θ).roots, (-wtN (nf 3)) α = 2 → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) (-wtN (nf 3)) 2,
        (f * y * f⁻¹ * y⁻¹)⁻¹ * x ∈ Datum.RFil (twistedDatum k θ) (-wtN (nf 3)) (2 + 1)) :
    (∀ z ∈ RadN k θ (nf 3) 1, f * z = z * f → z = 1) ∧
    (∀ z ∈ NegRadN k θ (nf 3) 1, f * z = z * f → z = 1) := by
  obtain ⟨⟨hF1, hF1e⟩, ⟨hF2, hF2e⟩⟩ := radFilt_N hθ (nf 3)
  have hfL := G1two_le_leviN hθ hf
  exact ⟨fpf_side hθ (wtN (nf 3)) ⟨hF1, hF1e⟩ f hfL hs1p hs2p,
    fpf_side hθ (-wtN (nf 3)) ⟨hF2, hF2e⟩ f hfL hs1n hs2n⟩

end CFSG.LeanEval.Ore.TwistedE6Core
