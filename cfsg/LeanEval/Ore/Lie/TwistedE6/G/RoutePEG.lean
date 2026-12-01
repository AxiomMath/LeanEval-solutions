module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePSkel
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviInputs
public import LeanEval.Ore.Lie.ExcSmall.ParabolicEG

/-!
# ²E₆(5): twisted route P, parabolic Ellers–Gordeev assembly (`routeP_e6t_proved`)

Proof of the statement of `routeP_e6t` (RoutePSkel) from the Gauss decomposition, `posDecomp_P`,
`negDecomp_P`, `levi_factor_e6t`, `exists_levelTorus_P`, `radFilt_e6t` and
`mem_commutatorSet_of_parabolic`.  Template: ³D₄ `routeP_tw`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Blueprint CFSG.LieType.Steinberg.Minuscule

variable {k : Type} [Field k] {θ : k →+* k}

/-- Abstract group theory: if `c` normalises the filtration and has no fixed point on each layer
`F k / F (k+1)` (`k ≤ 3`), then `c` centralises no `y ≠ 1` of `F 1`. -/
theorem fpf_of_layers_e6 {G : Type*} [Group G] (F : ℕ → Subgroup G) (hlast : F 4 = ⊥)
    (c : G) (hlayer : ∀ k, 1 ≤ k → k ≤ 3 → ∀ y ∈ F k, c * y * c⁻¹ * y⁻¹ ∈ F (k + 1) →
      y ∈ F (k + 1)) :
    ∀ y ∈ F 1, c * y = y * c → y = 1 := by
  have key : ∀ k, 1 ≤ k → k ≤ 4 → ∀ y ∈ F k, c * y = y * c → y = 1 := by
    intro k hk1 hk4
    induction' h : 4 - k with n ih generalizing k
    · have : k = 4 := by omega
      subst this
      intro y hy _
      rw [hlast] at hy
      exact Subgroup.mem_bot.1 hy
    · intro y hy hcomm
      have hk3 : k ≤ 3 := by omega
      have h1 : c * y * c⁻¹ * y⁻¹ ∈ F (k + 1) := by
        have : c * y * c⁻¹ * y⁻¹ = 1 := by rw [hcomm]; group
        rw [this]; exact one_mem _
      exact ih (k + 1) (by omega) (by omega) (by omega) y (hlayer k hk1 hk3 y hy h1) hcomm
  exact key 1 le_rfl (by norm_num)

theorem routeP_e6t_proved [Finite k] (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) (g : fixedGroup k θ)
    (hgauss : ∃ kk : fixedGroup k θ, ∃ v ∈ negUnipotent (twistedDatum k θ),
      ∃ u ∈ posUnipotent (twistedDatum k θ), kk * g * kk⁻¹ = v * u) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, V, hV, U, hU, hkg⟩ := hgauss
  obtain ⟨x0, hx0, v0, hv0, rfl⟩ := negDecomp_P hθ V hV
  obtain ⟨u0, hu0, y0, hy0, rfl⟩ := posDecomp_P hθ U hU
  obtain ⟨b₁, hb₁, n, hn, hunip, hfac⟩ := levi_factor_e6t' hθ hk hFr v0 hv0 u0 hu0
  obtain ⟨z, hzL, hzc, hz⟩ := exists_levelTorus_P hθ hk hFr
  obtain ⟨⟨FR, hFR⟩, ⟨FN, hFN⟩⟩ := radFilt_e6t (k := k) hθ
  set c := z * b₁ with hc
  have hcL : c ∈ LeviP k θ hθ := mul_mem hzL hb₁
  have hLQ : ∀ x ∈ LeviP k θ hθ, x ∈ Subgroup.normalizer (RadP k θ 1 : Set (fixedGroup k θ)) := by
    intro x hx
    have := FR.norm 1 le_rfl hx
    rwa [FR.first] at this
  have hLQm : ∀ x ∈ LeviP k θ hθ,
      x ∈ Subgroup.normalizer (NegRadP k θ 1 : Set (fixedGroup k θ)) := by
    intro x hx
    have := FN.norm 1 le_rfl hx
    rwa [FN.first] at this
  have hcQ : ∀ y ∈ RadP k θ 1, c * y = y * c → y = 1 := by
    have := fpf_of_layers_e6 FR.F FR.last c
      (fun m h1 h3 y hy h => by
        have e : ∀ m : ℕ, FR.F m = RadP k θ m := hFR
        rw [e] at hy h ⊢
        exact (hz b₁ hb₁ hunip m h1 h3).1 y hy h)
    rw [FR.first] at this
    exact this
  have hcQm : ∀ y ∈ NegRadP k θ 1, c * y = y * c → y = 1 := by
    have := fpf_of_layers_e6 FN.F FN.last c
      (fun m h1 h3 y hy h => by
        have e : ∀ m : ℕ, FN.F m = NegRadP k θ m := hFN
        rw [e] at hy h ⊢
        exact (hz b₁ hb₁ hunip m h1 h3).2 y hy h)
    rw [FN.first] at this
    exact this
  set d := n * c⁻¹ * n⁻¹ with hd
  have hdL : d ∈ LeviP k θ hθ := mul_mem (mul_mem hn (inv_mem hcL)) (inv_mem hn)
  have hdQ : ∀ y ∈ RadP k θ 1, d * y = y * d → y = 1 := by
    intro y hy hyd
    have hy' : n⁻¹ * y * n ∈ RadP k θ 1 := by
      have := (Subgroup.mem_normalizer_iff.mp (hLQ _ (inv_mem hn)) y).mp hy
      simpa using this
    have h1 : c * (n⁻¹ * y * n) = (n⁻¹ * y * n) * c := by
      have h2 : c⁻¹ * (n⁻¹ * y * n) = (n⁻¹ * y * n) * c⁻¹ := by
        have := congrArg (fun x => n⁻¹ * x * n) hyd
        simp only [hd] at this
        simpa [mul_assoc] using this
      have := congrArg (fun x => c * x * c) h2
      simpa [mul_assoc] using this.symm
    have h3 := hcQ _ hy' h1
    have : y = n * (n⁻¹ * y * n) * n⁻¹ := by group
    rw [this, h3]; group
  have hzn : z * (b₁ * n * b₁⁻¹) = (b₁ * n * b₁⁻¹) * z :=
    hzc _ (mul_mem (mul_mem hb₁ hn) (inv_mem hb₁))
  have hcd : c * d = b₁ * (n * b₁⁻¹ * n⁻¹) := by
    simp only [hc, hd, mul_inv_rev]
    calc z * b₁ * (n * (b₁⁻¹ * z⁻¹) * n⁻¹)
        = z * (b₁ * n * b₁⁻¹) * z⁻¹ * n⁻¹ := by group
      _ = (b₁ * n * b₁⁻¹) * z * z⁻¹ * n⁻¹ := by rw [hzn]
      _ = _ := by group
  refine mem_commutatorSet_of_parabolic (RadP k θ 1) (NegRadP k θ 1) g
    ⟨kk, x0, c, d, n, y0, hx0, hy0, ?_, rfl, hLQm c hcL, hLQ d hdL, hcQm, hdQ⟩
  rw [hcd, ← hfac, hkg]; group

end CFSG.LeanEval.Ore.TwistedE6Core
