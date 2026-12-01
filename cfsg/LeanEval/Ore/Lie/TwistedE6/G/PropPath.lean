module

public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import LeanEval.Ore.Lie.GaussAbstract.PropAbsS

/-!
# ²E₆ item I3(C): the path assembly of `e6t_prop` from the six directed edge steps

Nodes `0 – 1 – 2 – 3` of the relative `F₄` diagram (GaussCore indices).  A forward pass
`0 → 1 → 2 → 3` (from the starting coordinate) reaches a nonzero coordinate at `3`, then a backward
pass `3 → 2 → 1 → 0` that preserves the higher coordinates (through `DirtProp`) gives all four.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem e6t_prop_of_edges
    (E01 : EdgeStep (e6tCore hθ bad) ⟨1, by decide⟩ ⟨0, by decide⟩ ∅)
    (E12 : EdgeStep (e6tCore hθ bad) ⟨2, by decide⟩ ⟨1, by decide⟩ ∅)
    (E23 : EdgeStep (e6tCore hθ bad) ⟨3, by decide⟩ ⟨2, by decide⟩ ∅)
    (E32 : EdgeStep (e6tCore hθ bad) ⟨2, by decide⟩ ⟨3, by decide⟩ ∅)
    (E21 : EdgeStep (e6tCore hθ bad) ⟨1, by decide⟩ ⟨2, by decide⟩ {⟨3, by decide⟩})
    (E10 : EdgeStep (e6tCore hθ bad) ⟨0, by decide⟩ ⟨1, by decide⟩ {⟨2, by decide⟩, ⟨3, by decide⟩})
    {V T U : fixedGroup k θ}
    (hV : V ∈ Neg (θ := θ)) (hT : T ∈ Tor hθ) (hU : U ∈ Pos (θ := θ)) {j : Fin (Tag.rank .F4)}
    {b : Apar θ j} (hb : b ≠ 0) (hC : (e6tCore hθ bad).Coord j U b) :
    ∃ kk : fixedGroup k θ, ∃ V' T' U' : fixedGroup k θ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (θ := θ) ∧ T' ∈ Tor hθ ∧
      U' ∈ Pos (θ := θ) ∧ ∀ j' : Fin (Tag.rank .F4), ∃ b' : Apar θ j', b' ≠ 0 ∧
        (e6tCore hθ bad).Coord j' U' b' := by
  have hnil : ∀ {W : fixedGroup k θ},
      ∀ i ∈ (∅ : Finset (Fin (Tag.rank .F4))), ∃ b : Apar θ i, b ≠ 0 ∧
        (e6tCore hθ bad).Coord i W b := fun i hi => absurd hi (Finset.notMem_empty i)
  -- stage 1: reach a nonzero coordinate at node 3
  have stage1 : ∃ kk : fixedGroup k θ, ∃ V1 T1 U1 : fixedGroup k θ,
      kk * (V * T * U) * kk⁻¹ = V1 * T1 * U1 ∧ V1 ∈ Neg (θ := θ) ∧ T1 ∈ Tor hθ ∧
      U1 ∈ Pos (θ := θ) ∧ ∃ b3 : Apar θ ⟨3, by decide⟩, b3 ≠ 0 ∧
        (e6tCore hθ bad).Coord ⟨3, by decide⟩ U1 b3 := by
    rcases j with ⟨_ | _ | _ | _ | n, hn⟩
    · obtain ⟨kk1, V1, T1, U1, e1, hV1, hT1, hU1, -, ⟨b1, hb1, hC1⟩, -⟩ := E01 hV hT hU hb hC hnil
      obtain ⟨kk2, V2, T2, U2, e2, hV2, hT2, hU2, -, ⟨b2, hb2, hC2⟩, -⟩ := E12 hV1 hT1 hU1 hb1 hC1 hnil
      obtain ⟨kk3, V3, T3, U3, e3, hV3, hT3, hU3, -, ⟨b3, hb3, hC3⟩, -⟩ := E23 hV2 hT2 hU2 hb2 hC2 hnil
      exact ⟨kk3 * kk2 * kk1, V3, T3, U3, by rw [← e3, ← e2, ← e1]; group, hV3, hT3, hU3, b3, hb3, hC3⟩
    · obtain ⟨kk2, V2, T2, U2, e2, hV2, hT2, hU2, -, ⟨b2, hb2, hC2⟩, -⟩ := E12 hV hT hU hb hC hnil
      obtain ⟨kk3, V3, T3, U3, e3, hV3, hT3, hU3, -, ⟨b3, hb3, hC3⟩, -⟩ := E23 hV2 hT2 hU2 hb2 hC2 hnil
      exact ⟨kk3 * kk2, V3, T3, U3, by rw [← e3, ← e2]; group, hV3, hT3, hU3, b3, hb3, hC3⟩
    · obtain ⟨kk3, V3, T3, U3, e3, hV3, hT3, hU3, -, ⟨b3, hb3, hC3⟩, -⟩ := E23 hV hT hU hb hC hnil
      exact ⟨kk3, V3, T3, U3, e3, hV3, hT3, hU3, b3, hb3, hC3⟩
    · exact ⟨1, V, T, U, by simp, hV, hT, hU, b, hb, hC⟩
    · exfalso
      have : Tag.rank .F4 = 4 := rfl
      omega
  obtain ⟨kk1, V1, T1, U1, e1, hV1, hT1, hU1, b3, hb3, hC3⟩ := stage1
  -- stage 2: backward pass
  obtain ⟨kk2, V2, T2, U2, e2, hV2, hT2, hU2, ⟨b3', hb3', hC3'⟩, ⟨b2, hb2, hC2⟩, -⟩ :=
    E32 hV1 hT1 hU1 hb3 hC3 hnil
  obtain ⟨kk3, V3, T3, U3, e3, hV3, hT3, hU3, ⟨b2', hb2', hC2'⟩, ⟨b1, hb1, hC1⟩, hS3⟩ :=
    E21 hV2 hT2 hU2 hb2 hC2 (by
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact ⟨b3', hb3', hC3'⟩)
  obtain ⟨b3'', hb3'', hC3''⟩ := hS3 ⟨3, by decide⟩ (Finset.mem_singleton_self _)
  obtain ⟨kk4, V4, T4, U4, e4, hV4, hT4, hU4, ⟨b1', hb1', hC1'⟩, ⟨b0, hb0, hC0⟩, hS4⟩ :=
    E10 hV3 hT3 hU3 hb1 hC1 (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨b2', hb2', hC2'⟩
      · exact ⟨b3'', hb3'', hC3''⟩)
  refine ⟨kk4 * kk3 * kk2 * kk1, V4, T4, U4, by rw [← e4, ← e3, ← e2, ← e1]; group, hV4, hT4, hU4, ?_⟩
  intro j'
  rcases j' with ⟨_ | _ | _ | _ | n, hn⟩
  · exact ⟨b0, hb0, hC0⟩
  · exact ⟨b1', hb1', hC1'⟩
  · obtain ⟨b, hb', hC'⟩ := hS4 ⟨2, by decide⟩ (by simp)
    exact ⟨b, hb', hC'⟩
  · obtain ⟨b, hb', hC'⟩ := hS4 ⟨3, by decide⟩ (by simp)
    exact ⟨b, hb', hC'⟩
  · exfalso
    have : Tag.rank .F4 = 4 := rfl
    omega

end CFSG.LeanEval.Ore.TwistedE6Core
