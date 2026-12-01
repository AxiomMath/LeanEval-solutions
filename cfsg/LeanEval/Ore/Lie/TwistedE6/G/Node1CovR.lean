module

public import LeanEval.Ore.Lie.TwistedE6.G.Node1Cov

/-!
# ²E₆(3), node 1: `ThreeCovR` from the SL₃(F₉) cover, `Node1Omega` and the fpf of the two sources
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem cube_of_card9 (hk : Nat.card k = 9) :
    ∀ u : kˣ, u ∈ fixedUnits θ → ∃ t0 : kˣ, t0 ^ 3 = u := by
  intro u _
  refine ⟨u ^ 3, ?_⟩
  classical
  haveI : Fintype k := Fintype.ofFinite k
  have h9 : Fintype.card k = 9 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have := FiniteField.pow_card (u : k)
  rw [h9] at this
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul]
  simpa using this

/-- the covers of `SL₃(k)` for the two sources -/
@[expose] def Cov3 (θ : k →+* k) : Prop :=
  ∃ α : k, α ^ 2 = α + 1 ∧
    (∀ A : SL(3, k), A ≠ 1 → ∃ P Q : SL(3, k),
      A = P * srcC3A α * P⁻¹ * (Q * alphaSL θ (srcC3A α)⁻¹ * Q⁻¹)) ∧
    (∀ A : SL(3, k), A ≠ 1 → ∃ P Q : SL(3, k),
      A = P * srcC3B α * P⁻¹ * (Q * alphaSL θ (srcC3B α)⁻¹ * Q⁻¹))

/-- **`ThreeCovR`** from the matrix covers, `ω`, and the fpf of the two sources. -/
theorem threeCovR_of (hk : Nat.card k = 9) (hfix : Nat.card (Apar θ j3) = 3)
    (Ω : ∃ ω : fixedGroup k θ, Node1Omega hθ ω) (cov : Cov3 θ)
    (fpfA : ∀ α : k, α ^ 2 = α + 1 → ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1A, srcC3A α) * z = z * Node1Pi hθ (srcC1A, srcC3A α) → z = 1)
    (fpfB : ∀ α : k, α ^ 2 = α + 1 → ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1B, srcC3B α) * z = z * Node1Pi hθ (srcC1B, srcC3B α) → z = 1) :
    ThreeCovR hθ := by
  intro ℓ hℓ hnot
  obtain ⟨x, rfl⟩ := G1N_le_G1node1 hθ hℓ
  obtain ⟨ω, hω⟩ := Ω
  obtain ⟨α, hα, covA, covB⟩ := cov
  have ht := htor_of_cube hθ (cube_of_card9 hk) (-1 : (Apar θ j3)ˣ)
  have hx3 : x.2 ≠ 1 := by
    intro h
    apply hnot
    refine ⟨x.1, ?_⟩
    rw [Node1Pi_apply, h, map_one, mul_one]
  by_cases h1 : x.1 = -1
  · obtain ⟨a, b, P2, Q2, hq⟩ := sl2B_card3 hfix
    obtain ⟨P3, Q3, h3⟩ := covB x.2 hx3
    exact assemble_classProd hθ ht hω srcC1B (srcC3B α) (fpfB α hα) x a b P2 Q2 P3 Q3
      (by rw [h1]; exact hq) h3
  · obtain ⟨a, b, P2, Q2, hq⟩ := sl2A_card3 hfix x.1 h1
    obtain ⟨P3, Q3, h3⟩ := covA x.2 hx3
    exact assemble_classProd hθ ht hω srcC1A (srcC3A α) (fpfA α hα) x a b P2 Q2 P3 Q3 hq h3

end CFSG.LeanEval.Ore.TwistedE6Core
