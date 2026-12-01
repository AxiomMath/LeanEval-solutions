module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE23
public import LeanEval.Ore.Lie.TwistedE6.G.PropE12g
public import LeanEval.Ore.Lie.TwistedE6.G.Dirt
public import LeanEval.Ore.Lie.TwistedE6.G.PropEdge

/-!
# ²E₆ item I3(C): the orbit–orbit edge steps `0 – 1` (proved in `PropEdge.lean`)

* `e6t_edge_01`, `e6t_edge_10`: cb375a49 (branch `-2e6-prop-c`);
* (`e6t_E12`, `e6t_E21`: done by 55737759 in `PropE12g.lean`.)
Delete the corresponding stub when the proof lands in its own file.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6 CFSG.ClassicalInvolution.ModelFacts
  CFSG.LeanEval.Ore.GaussAbstract

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem e6t_edge_01 (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    EdgeStep (e6tCore hθ (badE6 θ)) ⟨1, by decide⟩ ⟨0, by decide⟩ ∅ :=
  e6t_edge_01' hθ hq hFr hcard

theorem e6t_edge_10 (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2)
    (hdirt : DirtProp (e6tCore hθ (badE6 θ))) :
    EdgeStep (e6tCore hθ (badE6 θ)) ⟨0, by decide⟩ ⟨1, by decide⟩
      {⟨2, by decide⟩, ⟨3, by decide⟩} :=
  e6t_edge_10' hθ hq hFr hcard hdirt

end CFSG.LeanEval.Ore.TwistedE6Core
