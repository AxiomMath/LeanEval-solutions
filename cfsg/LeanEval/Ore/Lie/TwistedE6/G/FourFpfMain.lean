module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfZ
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Final

/-!
# ²E₆(4) node 0: layer 1 of the fixed-point-free argument
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6G
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem pres_gs (σ : ℤ) {X : Module.End k (Fin e6Data.d →₀ k)} (h : Pres G2 X) : Pres (Gs σ) X := by
  intro a b hne
  have := h a b hne
  unfold Gs; rw [this]

/-- **Layer 1.** `g = z^m * F` with `F ∈ LeviN` and the eigenvalue certificate for `F` on `Lsp σ`. -/
theorem fpf_layer1 (hθ : ∀ c, θ (θ c) = c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (ν : kˣ)
    (hν1 : ν ≠ 1) (hν3 : ν ^ 3 = 1) {z : fixedGroup k θ} (hzL : z ∈ LeviN k θ (nf 0) hθ)
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    (m : ℤ) (hm : ¬ 3 ∣ m) {F : fixedGroup k θ} (hF : F ∈ LeviN k θ (nf 0) hθ)
    (hcert : ∀ c : k, c ^ 3 = 1 → c ≠ 1 → ∀ X ∈ Lsp k σ, c • (Ef F * X * Ef F⁻¹) = X → X = 0) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 1,
      (z ^ m * F) * y * (z ^ m * F)⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2 := by
  intro y hy hc
  set g := z ^ m * F with hg
  have hgL : g ∈ LeviN k θ (nf 0) hθ := Subgroup.mul_mem _ (Subgroup.zpow_mem _ hzL m) hF
  obtain ⟨hP1, hP2⟩ := levi_pres hθ hgL
  obtain ⟨h3, v, hv, h6⟩ := rad_C hσ hθ hy
  have hcs : Sh (Gs σ) (3 * 2) (Ef (g * y * g⁻¹ * y⁻¹) - 1) :=
    sh_of_rfil hσ hθ (m := 2) (by norm_num) hc
  have hEc : Ef (g * y * g⁻¹ * y⁻¹) = Ef g * Ef y * Ef g⁻¹ * Ef y⁻¹ := by
    simp only [Ef_mul]
  rw [hEc] at hcs
  have hcert' : ∀ v' ∈ Lsp k σ, Ef g * v' * Ef g⁻¹ = v' → v' = 0 := by
    intro v' hv' he
    have hAd : Ad g v' = v' := he
    have hAd' := hAd
    rw [hg, Ad_mul] at hAd'
    have h1 : Ad F v' = Ad (z ^ m)⁻¹ v' := by
      have := congrArg (Ad (z ^ m)⁻¹) hAd'
      rwa [← Ad_mul, inv_mul_cancel, Ad_one] at this
    rw [← zpow_neg, ad_zpow hzx σ (-m) hv'] at h1
    have hord : orderOf ν = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact orderOf_eq_prime hν3 hν1
    have hc3 : (((ν ^ (m * σ) : kˣ) : k)) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      simp [hν3]
    have hc1 : (((ν ^ (m * σ) : kˣ) : k)) ≠ 1 := by
      intro h
      have h' : ν ^ (m * σ) = 1 := Units.ext (by simpa using h)
      rw [← orderOf_dvd_iff_zpow_eq_one, hord] at h'
      apply hm
      rcases hσ with rfl | rfl
      · simpa using h'
      · simpa using h'
    refine hcert _ hc3 hc1 v' hv' ?_
    have e : Ef F * v' * Ef F⁻¹ = Ad F v' := rfl
    rw [e, h1, smul_smul, ← Units.val_mul, ← zpow_add]
    have : m * σ + -m * σ = 0 := by ring
    rw [this]; simp
  have := fixed_to_sh6 hσ (Ef_mul_inv g) (Ef_inv_mul g) (Ef_mul_inv y) (Ef_inv_mul y)
    ⟨pres_gs σ hP1, pres_gs σ hP2⟩ h3 v hv h6 (by simpa using hcs) hcert'
  exact fpf_kernel hθ hσ hy (by simpa using this)

end CFSG.LeanEval.Ore.TwistedE6Core
