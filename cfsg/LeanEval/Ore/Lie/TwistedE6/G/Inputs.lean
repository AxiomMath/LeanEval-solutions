module

public import CFSG.LieType.Steinberg.TwistedE6.Defs
public import CFSG.LieType.Steinberg.BruhatWeyl
public import LeanEval.Ore.Lie.TwistedE6.G.GaussTw
public import LeanEval.Ore.Lie.TwistedE6.G.Reg
public import LeanEval.Ore.Lie.TwistedE6.G.FixedCard

/-!
# ²E₆(q): the two inputs of the bridge (Gauss decomposition, regular element)

Both are stated on the Steinberg model `G = fixedGroup k θ` with `|k| = q²`, `θ c = c^q`; they are
now derived from `e6t_gauss_twisted` (`GaussTw.lean`) and `exists_regular_e6t` (`Reg.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.E6T

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal

/-- **Input (a)**: every non-central element of `²E₆(q)` is conjugate into `Neg · Pos`, `5 ≤ q`. -/
theorem e6t_gauss {k : Type} [Field k] [Finite k] (θ : k →+* k) (q : ℕ)
    (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = q ^ 2) (hFr : ∀ c, θ c = c ^ q) (hq : 5 ≤ q)
    (g : fixedGroup k θ) (hg : g ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ (kk V' U' : fixedGroup k θ), V' ∈ negUnipotent (twistedDatum k θ) ∧
      U' ∈ posUnipotent (twistedDatum k θ) ∧ kk * g * kk⁻¹ = V' * U' := by
  have hc : Nat.card (CFSG.ClassicalInvolution.ModelFacts.fixedFieldE6 θ) = q :=
    TwistedE6Core.card_eqLocusField_eq (by omega) hk hFr
  have hq' : TwistedE6Core.q0E6 ≤ Nat.card (CFSG.ClassicalInvolution.ModelFacts.fixedFieldE6 θ) := by
    rw [hc]; exact hq
  obtain ⟨kk, V', U', hV', hU', he⟩ := TwistedE6Core.e6t_gauss_twisted hθ hq'
    (by rw [hc]; exact hFr) (by rw [hc]; exact hk) g hg
  exact ⟨kk, V', U', hV', hU', he⟩

/-- **Input (b)**: a regular torus element normalising `Pos` and `Neg` (`7 ≤ q`; none at `q = 5`). -/
theorem e6t_regular {k : Type} [Field k] [Finite k] (θ : k →+* k) (q : ℕ)
    (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = q ^ 2) (hFr : ∀ c, θ c = c ^ q) (hq : 7 ≤ q) :
    ∃ h : fixedGroup k θ,
      (∀ u ∈ posUnipotent (twistedDatum k θ), h * u * h⁻¹ ∈ posUnipotent (twistedDatum k θ)) ∧
      (∀ u ∈ posUnipotent (twistedDatum k θ), h * u = u * h → u = 1) ∧
      (∀ v ∈ negUnipotent (twistedDatum k θ), h * v * h⁻¹ ∈ negUnipotent (twistedDatum k θ)) ∧
      (∀ v ∈ negUnipotent (twistedDatum k θ), h * v = v * h → v = 1) :=
  TwistedE6G.exists_regular_e6t hq hθ hFr hk

end CFSG.LeanEval.Ore.E6T
