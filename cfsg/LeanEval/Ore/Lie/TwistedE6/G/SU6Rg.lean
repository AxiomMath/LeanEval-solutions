module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Final
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi

/-!
# ²E₆ at node 0: relative Gauss–Lang with `G1 = range su6Hom` (char 2, `|k| = 16`)

The covering hypothesis of the coset datum reduces to the pure matrix statement `SU6Cover S ε` on
`SU₆ θ = {g ∈ SL₆(k) | τ g = g}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- **The pure matrix input** on `SU₆ θ`: every `A` is `P S P⁻¹ · Q S^ε Q⁻¹`. -/
@[expose] def SU6Cover (S : SU6 θ) (ε : ℤ) : Prop :=
  ∀ A : SU6 θ, ∃ P Q : SU6 θ, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)

theorem cover_of_su6 (hθ : ∀ c, θ (θ c) = c) {S : SU6 θ} {ε : ℤ} (h : SU6Cover S ε) :
    ∀ A ∈ (su6Hom θ).range, ∃ P ∈ (su6Hom θ).range, ∃ Q ∈ (su6Hom θ).range,
      A = P * su6Hom θ S * P⁻¹ * (Q * (su6Hom θ S) ^ ε * Q⁻¹) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨P, Q, hx⟩ := h x
  refine ⟨su6Hom θ P, ⟨P, rfl⟩, su6Hom θ Q, ⟨Q, rfl⟩, ?_⟩
  conv_lhs => rw [hx]
  simp only [map_mul, map_inv, map_zpow]

/-- **RG at node 0 (²A₅ = SU₆).** -/
theorem rg0_mem_commutatorSet (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4)
    (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j))
    (g : fixedGroup k θ)
    (hdatum : ∀ t : fixedGroup k θ, t ∈ Tor hθ → ∃ (a b ω : fixedGroup k θ) (S D : SU6 θ) (ε : ℤ),
      a ∈ LeviN k θ (nf 0) hθ ∧ b ∈ LeviN k θ (nf 0) hθ ∧
      (∀ w ∈ LeviN k θ (nf 0) hθ, a * w = w * a) ∧ (∀ w ∈ LeviN k θ (nf 0) hθ, b * w = w * b) ∧
      t = a * b * su6Hom θ D ∧
      (∀ z ∈ NegRadN k θ (nf 0) 1, (a * su6Hom θ S) * z = z * (a * su6Hom θ S) → z = 1) ∧
      (∀ z ∈ RadN k θ (nf 0) 1,
        (b * (su6Hom θ S) ^ ε) * z = z * (b * (su6Hom θ S) ^ ε) → z = 1) ∧
      ω * (a * su6Hom θ S)⁻¹ * ω⁻¹ = b * (su6Hom θ S) ^ ε ∧ SU6Cover S ε) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, x, hx, v, hv, T, hT, u, hu, y, hy, he⟩ := rg1_e6t_explicit hθ (nf 0) h3 g
  obtain ⟨a, b, ω, S, D, ε, haL, hbL, hac, hbc, hteq, hfC, hfE, hω, hcov⟩ := hdatum T hT
  exact rg_coset_abs (RadN k θ (nf 0) 1) (NegRadN k θ (nf 0) 1) (LeviN k θ (nf 0) hθ)
    (su6Hom θ).range (range_su6Hom_le_levi hk hFr h2 hθ) (leviN_le_normalizer_rad hθ (nf 0))
    (leviN_le_normalizer_negRad hθ (nf 0)) g kk x y v u T a b ω (su6Hom θ S) (su6Hom θ D) ε hx hy
    (negLN0_le_range h2 hθ hv) (posLN0_le_range h2 hθ hu) he haL hbL hac hbc ⟨S, rfl⟩ ⟨D, rfl⟩ hteq
    hfC hfE hω (cover_of_su6 hθ hcov)

end CFSG.LeanEval.Ore.TwistedE6Core
