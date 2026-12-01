module

public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import LeanEval.Ore.Lie.TwistedE6.G.BaseMain

/-!
# ²E₆ item I3(B): the base case (assembly in `BaseMain.lean`; uses BaseAd4, BaseTor2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

/-- (B) **Base case.**  A non-central cell element has a cell conjugate with one nonzero `U⁺`
simple coordinate. -/
theorem e6t_base (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {V T U : fixedGroup k θ}
    (hV : V ∈ Neg (θ := θ)) (hT : T ∈ Tor hθ) (hU : U ∈ Pos (θ := θ))
    (hg : V * T * U ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ kk : fixedGroup k θ, ∃ V' T' U' : fixedGroup k θ, ∃ j : Fin (Tag.rank .F4),
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (θ := θ) ∧ T' ∈ Tor hθ ∧
      U' ∈ Pos (θ := θ) ∧ ∃ b : Apar θ j, b ≠ 0 ∧ (e6tCore hθ bad).Coord j U' b := by
  exact e6t_base_main hθ hq hFr hcard hV hT hU hg

end CFSG.LeanEval.Ore.TwistedE6Core
