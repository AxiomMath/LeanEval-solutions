module

public import LeanEval.Ore.Lie.TrialityD4.Fields
public import LeanEval.Ore.Lie.TwistedE6.G.TwoGaussBigCell
public import CFSG.LieType.Chevalley.LongestElement

/-!
# ³D₄(3) bit route, P1: the field-free big cell on the twisted D₄ group

Generic Bruhat argument (`TwoGaussBigCell`) instantiated for `twistedDatum σ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwoGauss

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
/-- **Big cell, all fields**: `kk g kk⁻¹ = V t u`, `V ∈ U⁻`, `t ∈ ⨆ hHat`, `u ∈ U⁺`. -/
theorem d4t_bigcell_all (g : twistedGroup σ) :
    ∃ kk : twistedGroup σ, ∃ V ∈ negUnipotent (twistedDatum σ), ∃ t ∈ ⨆ j, hHat σ j,
      ∃ u ∈ posUnipotent (twistedDatum σ), kk * g * kk⁻¹ = V * t * u := by
  have hct := twistedDatum_isCTGroupDatum σ hσ
  have hext := twistedDatum_steinbergExtras σ hσ
  obtain ⟨w0, hmax, -, himg, hsq, hl0, hlw⟩ := weyl_longest_element .G2
  have hsq' : w0 * w0 = 1 := by rw [← pow_two]; exact hsq
  have hlen' : ∀ w : WeylGroup .G2, (coxeterSystem .G2).length w +
      (coxeterSystem .G2).length (w * w0) = (coxeterSystem .G2).length w0 := fun w => by
    have h1 := hlw w
    have h2 := hmax w
    omega
  have hrev' : ∀ γ, IsRoot .G2 γ → 0 < height γ → height (w0 • γ) < 0 := fun γ hγ hpos => by
    have : w0 • γ ∈ {α | IsRoot .G2 α ∧ height α < 0} := by
      rw [← himg]; exact ⟨γ, ⟨hγ, hpos⟩, rfl⟩
    exact this.2
  exact exists_conj_neg_torus_pos hct hext w0 hmax hsq' (fun w => hlen' w)
    (fun γ hγ hpos => hrev' γ (isRoot_of_mem_twistedDatum_roots σ hγ) hpos) g

end CFSG.LeanEval.Ore.TrialityD4Core
