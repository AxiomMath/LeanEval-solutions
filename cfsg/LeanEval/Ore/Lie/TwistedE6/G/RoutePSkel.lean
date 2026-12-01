module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDecomp
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevel
public import LeanEval.Ore.Lie.TwistedE6.G.Inputs

/-!
# ²E₆(5): twisted route P, skeleton (statements)

Group `G = fixedGroup k θ`, `|k| = 25`, `θ = (·)^5`, relative datum of type `F₄`.  Maximal parabolic of
the relative node `1`: Levi `LeviP` (`A₁(5) × A₂(25)` and the torus), radical `RadP 1` filtered by
`RadP m`, `m = 1,2,3` (`RadFilt`, piece A: `radFilt_e6t`, proved), opposite `NegRadP`.

Pieces:
* (A) `radFilt_e6t` (RoutePFilt): proved.
* (D) `posDecomp_P`, `negDecomp_P`: `Pos = PosL · RadP 1`, `Neg = NegRadP 1 · NegL` (RoutePDecomp): proved.
* (ii) `levi_factor_e6t`: `v u = b₁ (n b₁⁻¹ n⁻¹)` in the Levi, `b₁` of 5-power order.
* (iii/iv) `exists_levelTorus_P`: the level torus `z`, central in the Levi, with `z b` fixed-point-free
  on every layer of `RadP`, `NegRadP` (from `exists_levelTorus_e6t`, `z_layer_fpf`, `zb_layer_fpf`).
* (EG) `routeP_e6t`: the parabolic Ellers–Gordeev assembly (`mem_commutatorSet_of_parabolic`).
* (Z) `e6t_five_routeP`: the statement of `E6T.e6t_five_commutator` from `e6t_gauss` and (EG).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem

variable {k : Type} [Field k] {θ : k →+* k}

/-- (iii/iv) **Level torus.**  `z ∈ Levi`, central in the Levi, such that for every unipotent `b` of
the Levi, `z b` is fixed-point-free on each layer `m = 1,2,3` of `RadP` and of `NegRadP`
(`z` acts on layer `m` by `μ^{m}`, `ord μ = 4 > 3`, `μ ∈ F_5^×`). -/
theorem exists_levelTorus_P [Finite k] (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) :
    ∃ z ∈ LeviP k θ hθ, (∀ b ∈ LeviP k θ hθ, z * b = b * z) ∧
      ∀ b ∈ LeviP k θ hθ, IsUnip 5 b → ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        (∀ y ∈ RadP k θ m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ RadP k θ (m + 1) →
          y ∈ RadP k θ (m + 1)) ∧
        (∀ y ∈ NegRadP k θ m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ NegRadP k θ (m + 1) →
          y ∈ NegRadP k θ (m + 1)) := by
  exact exists_levelTorus_P_proved hθ hk hFr

end CFSG.LeanEval.Ore.TwistedE6Core
