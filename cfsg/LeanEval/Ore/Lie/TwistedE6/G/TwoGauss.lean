module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoGaussBigCell
public import LeanEval.Ore.Lie.TwistedE6.G.Z2Tor
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi
public import CFSG.LieType.Chevalley.LongestElement

/-!
# ²E₆(2) (item T2-G): Gauss step 1 with no field-size hypothesis

The twisted datum has a Bruhat decomposition (`twistedDatum_steinbergExtras`), so every element
has a conjugate in `U⁻ T U⁺` (`TwoGaussBigCell`, `R(w) ⊆ R(w₀)R(w₀)`), without the pigeonhole bound
`3 ≤ |A_j|`.  Split into radical and Levi parts with `negDecomp_N` / `posDecomp_N`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.LeanEval.Ore.TwoGauss

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- **Big cell for ²E₆, all fields**: `kk g kk⁻¹ = V t u`, `V ∈ U⁻`, `t ∈ ⨆ hHat`, `u ∈ U⁺`. -/
theorem e6t_bigcell_all (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ V ∈ negUnipotent (twistedDatum k θ), ∃ t ∈ ⨆ j, hHat k θ j,
      ∃ u ∈ posUnipotent (twistedDatum k θ), kk * g * kk⁻¹ = V * t * u := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  have hext := twistedDatum_steinbergExtras θ hθ
  obtain ⟨w0, hmax, -, himg, hsq, hl0, hlw⟩ := weyl_longest_element .F4
  have hsq' : w0 * w0 = 1 := by rw [← pow_two]; exact hsq
  have hlen' : ∀ w : WeylGroup .F4, (coxeterSystem .F4).length w +
      (coxeterSystem .F4).length (w * w0) = (coxeterSystem .F4).length w0 := fun w => by
    have h1 := hlw w
    have h2 := hmax w
    omega
  have hrev' : ∀ γ, IsRoot .F4 γ → 0 < height γ → height (w0 • γ) < 0 := fun γ hγ hpos => by
    have : w0 • γ ∈ {α | IsRoot .F4 α ∧ height α < 0} := by
      rw [← himg]; exact ⟨γ, ⟨hγ, hpos⟩, rfl⟩
    exact this.2
  exact exists_conj_neg_torus_pos hct hext w0 hmax hsq' (fun w => hlen' w)
    (fun γ hγ hpos => hrev' γ (isRoot_of_mem_twistedDatum_roots θ hγ) hpos) g

include hθ in
/-- **T2-G.** Relative Gauss step 1 for `²E₆(q)` at the parabolic of relative node 3, no condition
on `|k|`. -/
theorem two_gauss_step1 [Finite k] (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ 3 1, ∃ vl ∈ G1two k θ, ∃ t ∈ ⨆ j, hHat k θ j,
      ∃ ul ∈ G1two k θ, ∃ y ∈ RadN k θ 3 1, kk * g * kk⁻¹ = x * (vl * t * ul) * y := by
  obtain ⟨kk, V, hV, t, ht, U, hU, he⟩ := e6t_bigcell_all hθ g
  obtain ⟨x, hx, v, hv, rfl⟩ := negDecomp_N 3 hθ V hV
  obtain ⟨u, hu, y, hy, rfl⟩ := posDecomp_N 3 hθ U hU
  exact ⟨kk, x, hx, v, Subgroup.mem_sup_left (negLN_le_G1N 3 hv), t, ht, u, Subgroup.mem_sup_left (posLN_le_G1N 3 hu),
    y, hy, by rw [he]; group⟩

end CFSG.LeanEval.Ore.TwistedE6Core
