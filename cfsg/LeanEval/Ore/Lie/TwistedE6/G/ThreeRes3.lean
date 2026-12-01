module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeRes2

/-!
# ²E₆(3), node 1: the pivot lemma (`three_pivot`, now proved)

`resolve_bad`: every big-cell state with a bad representative is `GoodCell`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
theorem resolve_bad (hk : Nat.card (fixedFieldE6 θ) = 3) (hne : (-1 : kˣ) ≠ 1)
    {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (ht : t ∈ ⨆ i, hHat k θ i) (h3 : ρ (nd 3) = -1) (hV : V ∈ Neg (θ := θ))
    (hu : u ∈ Pos (θ := θ)) : GoodCell θ (V * t * u) := by
  rcases fixedUnit_pm_one hk (chiHom (nd 3) ρ) (chiHom_fixed h.1) with hκ | hκ
  · obtain ⟨c, n, hn, hVe⟩ := B.neg_decomp hθ ⟨3, by decide⟩ hV
    by_cases hc : c = 0
    · subst hc
      rw [yy_zero, one_mul] at hVe
      subst hVe
      obtain ⟨q, hq, b, hue⟩ := B.pos_decomp hθ ⟨3, by decide⟩ hu
      by_cases hb : b = 0
      · subst hb
        rw [xx_zero, mul_one] at hue
        subst hue
        exact resolve_00 hθ hk hne h ht h3 hκ hn hq
      · exact resolve_b0 hθ h ht h3 hκ hV hq hb hue
    · exact resolve_c0 hθ h ht h3 hκ hV hu hc hn hVe
  · exact resolve_alpha hθ h ht h3 hκ hV hu

include hθ in
/-- **Big cell, good bit.** At `|F_q| = 3`: every element has a big-cell conjugate with torus part
in `G1N (nf 1)`.  (No centrality hypothesis is needed.) -/
theorem three_good (hk : Nat.card (fixedFieldE6 θ) = 3) (g : fixedGroup k θ) : GoodCell θ g := by
  obtain ⟨kk, V, hV, t, ht, u, hu, he⟩ := e6t_bigcell_all hθ g
  obtain ⟨ρ, hρ⟩ := exists_rep hθ ht
  have hρ3 : Units.map (θ : k →* k) (ρ (nd 3)) = ρ (nd 3) := (hρ.1 (nd 3)).symm
  by_cases h1 : ρ (nd 3) = 1
  · exact ⟨kk, V, t, u, he, hV, mem_G1N_of_rep hθ hρ h1, hu⟩
  · have hm1 : ρ (nd 3) = -1 := (fixedUnit_pm_one hk _ hρ3).resolve_left h1
    have hne : (-1 : kˣ) ≠ 1 := fun h' => h1 (hm1.trans h')
    exact GoodCell.of_conj kk he (resolve_bad hθ hk hne hρ ht hm1 hV hu)

end CFSG.LeanEval.Ore.TwistedE6Core
