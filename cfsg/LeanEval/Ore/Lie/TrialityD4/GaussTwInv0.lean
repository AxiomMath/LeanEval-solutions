module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwBase
public import LeanEval.Ore.Lie.TrialityD4.GaussTwProp

/-!
# ³D₄ item I3: the three pieces of `d4t_inv0` (skeleton)

`d4t_inv0` = (A) big cell + (B) base case + (C) propagation across the single edge of the G₂ diagram.
All three are sorried here; templates are the untwisted `GaussGeneric` (STEP 1, itself still open),
`GaussH2Base` and `GaussH2Prop`.  `Cell g` := `g ∈ Neg · Tor · Pos`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)
  {bad : Fin (Tag.rank .G2) → Fin (Tag.rank .G2) → ℕ}

/-- (B) **Base case.**  A non-central cell element has a cell conjugate with one nonzero `U⁺`
simple coordinate. -/
theorem d4t_base (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {V T U : twistedGroup σ}
    (hV : V ∈ Neg) (hT : T ∈ Tor hσ) (hU : U ∈ Pos)
    (hg : V * T * U ∉ Subgroup.center (twistedGroup σ)) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ, ∃ k : Fin (Tag.rank .G2),
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg ∧ T' ∈ Tor hσ ∧ U' ∈ Pos ∧
      ∃ b : Apar σ k, b ≠ 0 ∧ (d4tCore hσ bad).Coord k U' b :=
  d4t_base_main hσ hq hFr hcard hV hT hU hg

/-- (C) **Propagation** across the edge `0 — 1` of the G₂ diagram: one nonzero simple coordinate
gives both. -/
theorem d4t_prop (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {V T U : twistedGroup σ}
    (hV : V ∈ Neg) (hT : T ∈ Tor hσ) (hU : U ∈ Pos) {k : Fin (Tag.rank .G2)} {b : Apar σ k}
    (hb : b ≠ 0) (hC : (d4tCore hσ bad).Coord k U b) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg ∧ T' ∈ Tor hσ ∧ U' ∈ Pos ∧
      ∀ k' : Fin (Tag.rank .G2), ∃ b' : Apar σ k', b' ≠ 0 ∧ (d4tCore hσ bad).Coord k' U' b' := by
  exact d4t_prop_all hσ hq hFr hcard hV hT hU hb hC

end CFSG.LeanEval.Ore.TrialityD4Core
