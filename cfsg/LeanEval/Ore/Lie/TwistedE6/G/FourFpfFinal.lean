module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfMain
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpf2c

/-!
# ²E₆(4) node 0: fixed-point-freeness of `z^m F` on the radicals, from the two layer statements
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6G
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem rfil_last (hθ : ∀ c, θ (θ c) = c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 3 = ⊥ := by
  obtain ⟨⟨hF1, hF1e⟩, ⟨hF2, hF2e⟩⟩ := radFilt_N hθ (nf 0)
  rcases hσ with rfl | rfl
  · have h := hF1.last
    rw [hF1e, show Lmax (nf 0) = 2 from rfl] at h
    rw [← RadN0_eq]; exact_mod_cast h
  · have h := hF2.last
    rw [hF2e, show Lmax (nf 0) = 2 from rfl] at h
    rw [← NegRadN0_eq]; exact_mod_cast h

/-- two layer statements give fixed-point-freeness on the whole radical -/
theorem fpf_of_two_layers (hθ : ∀ c, θ (θ c) = c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (g : fixedGroup k θ)
    (l1 : ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 1,
      g * y * g⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2)
    (l2 : ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2,
      g * y * g⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 3 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 3) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 1, g * y = y * g → y = 1 := by
  have H := fpf_of_layers_gen 2 (fun m => Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) (m : ℤ))
    (by simpa using rfil_last hθ hσ) g (fun m hm1 hm2 => by
      interval_cases m
      · simpa using l1
      · simpa using l2)
  intro y hy
  exact H y (by simpa using hy)

include hθ in
/-- **Fixed-point-freeness of `z^m * su6Hom f` on `NegRadN` and of `z^m * (su6Hom f)⁻¹` on `RadN`**,
from the two eigenvalue certificates (`c ∈ {ω, ω²}` is not an eigenvalue of `Ad f` on the level
spans). -/
theorem four0_fpf_of_cert (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4) (h2 : (2 : k) = 0)
    (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1)
    (z : fixedGroup k θ) (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν))
    (hzL : z ∈ LeviN k θ (nf 0) hθ) (f : SU6 θ)
    (hcN : ∀ c : k, c ^ 3 = 1 → c ≠ 1 → ∀ X ∈ Lsp k (-1),
      c • (Ef (su6Hom θ f) * X * Ef (su6Hom θ f)⁻¹) = X → X = 0)
    (hcP : ∀ c : k, c ^ 3 = 1 → c ≠ 1 → ∀ X ∈ Lsp k 1,
      c • (Ef (su6Hom θ f)⁻¹ * X * Ef ((su6Hom θ f)⁻¹)⁻¹) = X → X = 0) :
    (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ NegRadN k θ (nf 0) 1,
        (z ^ m * su6Hom θ f) * y = y * (z ^ m * su6Hom θ f) → y = 1) ∧
      (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ RadN k θ (nf 0) 1,
        (z ^ m * (su6Hom θ f)⁻¹) * y = y * (z ^ m * (su6Hom θ f)⁻¹) → y = 1) := by
  obtain ⟨z', hz', -, hzx, -⟩ := exists_central0 hθ ν hν
  have hzz : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst hzz
  have hF : su6Hom θ f ∈ LeviN k θ (nf 0) hθ := su6Hom_mem_levi hk hFr h2 hθ f
  have hFi : (su6Hom θ f)⁻¹ ∈ LeviN k θ (nf 0) hθ := Subgroup.inv_mem _ hF
  constructor
  · intro m hm y hy
    rw [NegRadN0_eq] at hy
    exact fpf_of_two_layers hθ (Or.inr rfl) _
      (fpf_layer1 hθ (Or.inr rfl) ν hν1 hν3 hzL hzx m hm hF hcN)
      (su6_layer2 hθ ν hν hν1 hν2 hν3 z' hz f (-1) (Or.inr rfl) m hm).1 y (by simpa using hy)
  · intro m hm y hy
    rw [RadN0_eq] at hy
    exact fpf_of_two_layers hθ (Or.inl rfl) _
      (fpf_layer1 hθ (Or.inl rfl) ν hν1 hν3 hzL hzx m hm hFi hcP)
      (su6_layer2 hθ ν hν hν1 hν2 hν3 z' hz f 1 (Or.inl rfl) m hm).2 y (by simpa using hy)

end CFSG.LeanEval.Ore.TwistedE6Core
