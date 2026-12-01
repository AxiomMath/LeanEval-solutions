module

public import LeanEval.Ore.Lie.TwistedE6.G.BigCellInst
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen

/-!
# ²E₆: relative Gauss step 1 for the parabolic of a removed relative node `i` (item T1 / `RG1`)

Every `g` has a conjugate `x · (v T u) · y` with `x ∈ NegRadN i 1`, `y ∈ RadN i 1`,
`v ∈ NegLN i`, `T ∈ Tor`, `u ∈ PosLN i` (so `ℓ = v T u ∈ LeviN i`).  Only `3 ≤ |A_j|` is needed.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- The big cell with the weaker hypothesis `3 ≤ |A_j|`. -/
theorem e6t_bigcell_h3 (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j)) (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ V T U : fixedGroup k θ,
      kk * g * kk⁻¹ = V * T * U ∧ V ∈ Neg (θ := θ) ∧ T ∈ Tor hθ ∧ U ∈ Pos (θ := θ) := by
  haveI : ∀ j, Finite (Apar θ j) := instFiniteApar θ
  exact GaussCore.bigcell_conj (D := e6tCore hθ (fun _ _ => 0)) h3
    (e6t_hTP hθ) (e6t_hgen hθ) g

theorem negLN_le_leviN (i : Fin (Tag.rank .F4)) : NegLN k θ i ≤ LeviN k θ i hθ :=
  le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
    (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
      twistedRootGroup k θ β) β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left

theorem posLN_le_leviN (i : Fin (Tag.rank .F4)) : PosLN k θ i ≤ LeviN k θ i hθ :=
  le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
    (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
      twistedRootGroup k θ β) β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left

theorem tor_le_leviN (i : Fin (Tag.rank .F4)) : Tor hθ ≤ LeviN k θ i hθ :=
  (tor_le_hHat hθ).trans le_sup_right

/-- **RG1 (explicit torus part).** -/
theorem rg1_e6t_explicit (i : Fin (Tag.rank .F4)) (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j))
    (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ i 1, ∃ v ∈ NegLN k θ i, ∃ T ∈ Tor hθ,
      ∃ u ∈ PosLN k θ i, ∃ y ∈ RadN k θ i 1, kk * g * kk⁻¹ = x * (v * T * u) * y := by
  obtain ⟨kk, V, T, U, he, hV, hT, hU⟩ := e6t_bigcell_h3 hθ h3 g
  obtain ⟨x, hx, v, hv, rfl⟩ := negDecomp_N i hθ V hV
  obtain ⟨u, hu, y, hy, rfl⟩ := posDecomp_N i hθ U hU
  exact ⟨kk, x, hx, v, hv, T, hT, u, hu, y, hy, by rw [he]; group⟩

/-- **RG1.** `g ~ x ℓ y` with `x ∈ NegRadN i 1`, `ℓ ∈ LeviN i`, `y ∈ RadN i 1`. -/
theorem rg1_e6t (i : Fin (Tag.rank .F4)) (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j))
    (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ i 1, ∃ ℓ ∈ LeviN k θ i hθ, ∃ y ∈ RadN k θ i 1,
      kk * g * kk⁻¹ = x * ℓ * y := by
  obtain ⟨kk, x, hx, v, hv, T, hT, u, hu, y, hy, he⟩ := rg1_e6t_explicit hθ i h3 g
  exact ⟨kk, x, hx, v * T * u, mul_mem (mul_mem (negLN_le_leviN hθ i hv) (tor_le_leviN hθ i hT))
    (posLN_le_leviN hθ i hu), y, hy, he⟩

end CFSG.LeanEval.Ore.TwistedE6Core
