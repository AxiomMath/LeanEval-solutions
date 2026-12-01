module

public import LeanEval.Ore.Lie.TwistedE6.G.Helpers
public import LeanEval.Ore.Lie.TwistedE6.G.RootsRad
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePFiltGen

/-!
# ²E₆(q), twisted route P: definitions

Relative datum `twistedDatum k θ` of type `F₄`; weight `wt1 β = β(node 1)`; the maximal parabolic of the
relative node `1` has Levi `A₁(q)` (node 0) `× A₂(q²)` (nodes 2, 3) and radical filtered by
`wt1 ∈ {1,2,3}`.  `RadP m = RFil (twistedDatum k θ) wt1 m`, `NegRadP m = RFil _ (-wt1) m`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal

variable {k : Type} [Field k] {θ : k →+* k}

/-- A `p`-power-order (unipotent) element. -/
@[expose] def IsUnip (p : ℕ) (b : fixedGroup k θ) : Prop := ∃ N : ℕ, b ^ (p ^ N) = 1

/-- Central filtration of a radical `R` by levels `1 … 3`, stable under the Levi `L`. -/
structure RadFilt (R L : Subgroup (fixedGroup k θ)) where
  F : ℕ → Subgroup (fixedGroup k θ)
  first : F 1 = R
  last : F 4 = ⊥
  anti : ∀ m, F (m + 1) ≤ F m
  comm : ∀ m l, 1 ≤ m → 1 ≤ l → ∀ x ∈ F m, ∀ y ∈ F l, x * y * x⁻¹ * y⁻¹ ∈ F (m + l)
  norm : ∀ m, 1 ≤ m → L ≤ Subgroup.normalizer (F m : Set (fixedGroup k θ))

/-- the weight "coefficient of the relative node 1" -/
@[expose] def wt1 : (Fin (Tag.rank .F4) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ => ℤ) ⟨1, by decide⟩

theorem wt1_apply (β : Fin (Tag.rank .F4) → ℤ) : wt1 β = β ⟨1, by decide⟩ := rfl

variable (k θ)

/-- Layers of the radical of the maximal parabolic of node 1: root groups of weight `≥ m`. -/
abbrev RadP (m : ℤ) : Subgroup (fixedGroup k θ) :=
  TrialityD4Core.Datum.RFil (twistedDatum k θ) wt1 m

abbrev NegRadP (m : ℤ) : Subgroup (fixedGroup k θ) :=
  TrialityD4Core.Datum.RFil (twistedDatum k θ) (-wt1) m

/-- The Levi `A₁(q) × A₂(q²)` (with the full torus `⨆ hHat = Tor`): weight-`0` root groups and the
torus. (`hθ` is only kept for uniformity; the torus `⨆ i, hHat k θ i` contains `Tor hθ`.) -/
@[expose] def LeviP (hθ : ∀ c, θ (θ c) = c) : Subgroup (fixedGroup k θ) :=
  (⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0}, twistedRootGroup k θ β) ⊔
    ⨆ i, hHat k θ i

end CFSG.LeanEval.Ore.TwistedE6Core
