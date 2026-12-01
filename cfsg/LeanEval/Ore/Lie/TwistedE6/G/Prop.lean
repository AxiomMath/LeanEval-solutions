module

public import LeanEval.Ore.Lie.TwistedE6.G.PropPath
public import LeanEval.Ore.Lie.TwistedE6.G.PropEdgeStubs

/-!
# ²E₆ item I3(C): propagation along the F₄ diagram 3–2–1–0 (statement; sorried)

One nonzero simple coordinate gives all four (`GaussAbstract.propagate_abs` along the three edges).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem e6t_prop (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {V T U : fixedGroup k θ}
    (hV : V ∈ Neg (θ := θ)) (hT : T ∈ Tor hθ) (hU : U ∈ Pos (θ := θ)) {j : Fin (Tag.rank .F4)}
    {b : Apar θ j} (hb : b ≠ 0) (hC : (e6tCore hθ bad).Coord j U b) :
    ∃ kk : fixedGroup k θ, ∃ V' T' U' : fixedGroup k θ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (θ := θ) ∧ T' ∈ Tor hθ ∧
      U' ∈ Pos (θ := θ) ∧ ∀ j' : Fin (Tag.rank .F4), ∃ b' : Apar θ j', b' ≠ 0 ∧
        (e6tCore hθ bad).Coord j' U' b' := by
  have hdirt := e6t_dirt hθ (le_trans (by norm_num [q0E6]) hq) hFr
  exact e6t_prop_of_edges (bad := badE6 θ) hθ (e6t_edge_01 hθ hq hFr hcard)
    (e6t_E12 hθ hdirt hq hFr hcard) (e6t_edge_23 hθ hq) (e6t_edge_32 hθ hq)
    (e6t_E21 hθ hdirt hq hcard (by simp [badE6])) (e6t_edge_10 hθ hq hFr hcard hdirt) hV hT hU hb hC

end CFSG.LeanEval.Ore.TwistedE6Core
