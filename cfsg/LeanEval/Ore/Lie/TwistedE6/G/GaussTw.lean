module

public import LeanEval.Ore.Lie.TwistedE6.G.Inv0
public import LeanEval.Ore.Lie.TwistedE6.G.Dirt

/-!
# ²E₆ Gauss step on the Steinberg twisted group: assembly from items I2, I3

`e6t_gauss_twisted`: every non-central element of `fixedGroup k θ` is conjugate to `V'·U'`
(`V' ∈ U⁻`, `U' ∈ U⁺`), from `e6t_inv0`, `e6t_dirt`, `e6t_hK` and `GaussAbstract.iterate`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
theorem e6t_gauss_twisted (hq : q0E6 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) (g : fixedGroup k θ)
    (hg : g ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ kk : fixedGroup k θ, ∃ V' U' : fixedGroup k θ, V' ∈ Neg (θ := θ) ∧ U' ∈ Pos (θ := θ) ∧
      kk * g * kk⁻¹ = V' * U' := by
  obtain ⟨kk, -, V, T, U, he, hI⟩ := e6t_inv0 hθ hq hFr hcard g hg
  obtain ⟨kk2, -, V', U', hV', hU', he2⟩ := iterate (D := e6tCore hθ (badE6 θ))
    (e6t_dirt hθ hq hFr) (e6t_hK hθ hq hcard) (Tag.rank .F4) 0 (by simp) V T U hI
  exact ⟨kk2 * kk, V', U', hV', hU', by rw [← he2, ← he]; group⟩

end CFSG.LeanEval.Ore.TwistedE6Core
