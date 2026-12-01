module

public import LeanEval.Ore.Lie.TwistedE6.G.FourDatum
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Tor

/-!
# ²E₆(4): relative Gauss–Lang at node 0 from `four0_datum` (char 2, `|k| = 16`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
  CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}


theorem rg0_node0 (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4) (hθ : ∀ c, θ (θ c) = c)
    (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j)) (g : fixedGroup k θ) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  have h2 := char_two_of_card16 hk
  obtain ⟨ν, hν, hν1, hν2, hν3, hgen⟩ := node0_hyp hk hFr
  obtain ⟨z, hz, hdec⟩ := node0_tor_decomp hθ ν hν hν3 hgen
  obtain ⟨z', hz'L, hz', hcent', -⟩ := node0_central hθ ν hν hν1 hν2 hν3
  have hzz : z = z' := Subtype.ext (hz.trans hz'.symm)
  subst hzz
  obtain ⟨f, hcov, hpair⟩ := four0_datum hθ hk hFr ν hν hν1 hν2 hν3 z hz hz'L hcent'
  refine rg0_mem_commutatorSet hk hFr h2 hθ h3 g fun t ht => ?_
  obtain ⟨j, D, hD, rfl⟩ := hdec t ht
  obtain ⟨D0, hD0⟩ := G1N0_le_range h2 hθ hD
  obtain ⟨α, β, ω, hαβ, hneg, hpos, hreal⟩ := hpair j
  have hc : ∀ (m : ℤ), ∀ w ∈ LeviN k θ (nf 0) hθ, z ^ m * w = w * z ^ m := fun m w hw =>
    (Commute.zpow_left (hcent' w hw) m).eq
  refine ⟨z ^ α, z ^ β, ω, f, D0, -1, zpow_mem hz'L α, zpow_mem hz'L β, hc α, hc β, ?_, hneg, ?_, ?_, ?_⟩
  · rw [hD0, ← _root_.zpow_add, hαβ]
  · simpa [_root_.zpow_neg_one] using hpos
  · simpa [_root_.zpow_neg_one] using hreal
  · intro A
    obtain ⟨P, Q, h⟩ := hcov A
    exact ⟨P, Q, by simpa [_root_.zpow_neg_one] using h⟩

end CFSG.LeanEval.Ore.TwistedE6Core
