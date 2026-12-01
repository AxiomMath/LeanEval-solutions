module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd0
public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaise
public import LeanEval.Ore.Lie.TwistedE6.G.BaseLower

/-!
# ²E₆ base case (I3-base, adjoint route): the two hard steps (statements; sorried)

`tw_lower_step` (owner: `-2e6-base`, c5b8a56e) and `tw_raise_step` (owner: `-2e6-base-raise`, c8e45be8).
Templates: `tw_lower_step_core`, `tw_raise_step_main` of `TrialityD4/GaussTwLowerStep.lean`,
`GaussTwRaiseStep.lean` on `leaneval/ore_conjecture-3d4-i3`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.Chev
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- One `y_j(w)`-conjugation destroys the leading level of `U`. -/
theorem tw_lower_step (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {m : ℕ} (hm : 2 ≤ m)
    {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) (hA : RaisesHt m (tM U - 1))
    (hne : ¬ RaisesHt (m + 1) (tM U - 1)) :
    ∃ (j : Fin (Tag.rank .F4)) (w : Apar θ j), ¬ RaisesHt m (tM (yy hθ j (-w) * U * yy hθ j w) - 1) := by
  exact tw_lower_step_main hθ hq hFr hcard hm hA hne

/-- One `x_j(w)`-conjugation destroys the leading level of `V`. -/
theorem tw_raise_step (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {m : ℕ} (hm : 2 ≤ m)
    {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) (hA : LowersHt m (tM V - 1))
    (hne : ¬ LowersHt (m + 1) (tM V - 1)) :
    ∃ (j : Fin (Tag.rank .F4)) (w : Apar θ j), ¬ LowersHt m (tM (xx hθ j w * V * xx hθ j (-w)) - 1) := by
  exact tw_raise_step_main hθ hq hFr hcard hm hA hne

end CFSG.LeanEval.Ore.TwistedE6Core
