module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEdgeH2
public import LeanEval.Ore.Lie.TwistedE6.G.PropVec2
public import LeanEval.Ore.Lie.TwistedE6.G.PropNum
public import LeanEval.Ore.Lie.TwistedE6.G.Dirt
public import LeanEval.Ore.Lie.TwistedE6.G.BigCellInst
public import LeanEval.Ore.Lie.GaussAbstract.PropAbsS

/-!
# ²E₆ item I3(C): the orbit–orbit edges `0 – 1` (E01, E10)

One generic lemma `edge_orbit` (from `propagate_abs_S`, with `Φ = entry v w`, `N = 1`), instantiated
at the two directions.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6 CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the identification of the parameter field of an orbit node with `k` -/
@[expose] def parHom (θ : k →+* k) (j : Fin (Tag.rank .F4)) (hj : j.val < 2) : Apar θ j →+* k :=
  match j, hj with
  | ⟨0, _⟩, _ => RingHom.id k
  | ⟨1, _⟩, _ => RingHom.id k

theorem parHom_apply (j : Fin (Tag.rank .F4)) (hj : j.val < 2) (a : Apar θ j) :
    parHom θ j hj a = par j a := by
  match j, hj, a with
  | ⟨0, _⟩, _, (a : k) => rfl
  | ⟨1, _⟩, _, (a : k) => rfl

theorem affine_roots' {F : Type} [Fintype F] (f : F → k) (hf : Function.Injective f) (e0 κ : k)
    (he : ¬(κ = 0 ∧ e0 = 0)) :
    (open Classical in (Finset.univ.filter fun w : F => e0 + κ * f w = 0).card) ≤ 1 := by
  classical
  by_cases hκ : κ = 0
  · have he0 : e0 ≠ 0 := fun h => he ⟨hκ, h⟩
    rw [Finset.card_le_one]
    intro a ha
    simp [hκ, he0] at ha
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply hf
    have : κ * (f a - f b) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hκ
    · exact sub_eq_zero.1 h

theorem adj2_10 : adj2 ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by decide +kernel

theorem edge_orbit {bad} (js jt : Fin (Tag.rank .F4)) (hs : js.val < 2) (ht : jt.val < 2)
    (hne : js ≠ jt) {v : Fin e6Data.d} (hF : EdgeFacts js jt v) (hadj2 : adj2 js jt = 0)
    (hdirt : DirtProp (e6tCore hθ bad)) (S : Finset (Fin (Tag.rank .F4))) (hjS : jt ∉ S)
    (hAj : 3 ≤ Nat.card (Apar θ jt))
    (hAk : 1 + 2 + ∑ i ∈ S.erase js, (e6tCore hθ bad).bad js i ≤ Nat.card (Apar θ js)) :
    EdgeStep (e6tCore hθ bad) jt js S := by
  classical
  haveI : ∀ j, Finite (Apar θ j) := instFiniteApar θ
  haveI : Fintype (Apar θ js) := Fintype.ofFinite _
  intro V T U hV hT hU bk hbk hC hSb
  obtain ⟨kk, -, V', T', U', h1, h2, h3, h4, h5, h6, h7⟩ :=
    propagate_abs_S (e6tCore hθ bad) hdirt hne.symm S hjS (parHom θ jt ht) (parHom θ js hs)
      (parHom θ jt ht).injective (parHom θ js hs).injective
      (fun U => entry v (vW js jt v) (mat U)) 1 one_ne_zero
      (fun U a s b hCb => by
        rw [edge_H1 hθ hF U a s b hCb, parHom_apply, parHom_apply, mul_one])
      1 (fun U1 bk' bj hU1 hCk hCj hbk' hΦ => by
        obtain ⟨κ, e0, hκ, hx⟩ := edge_H2 hθ hF hne hadj2 hCk hΦ
        refine ⟨Finset.univ.filter fun w : Apar θ js => e0 + κ * par js w = 0,
          affine_roots' (par js) (par_injective js) e0 κ hκ, fun w hw c hc hc0 => ?_⟩
        have := hx w c hc
        rw [hc0, par_zero] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hw this.symm)
      hAj hAk hV hT hU hbk hC hSb
  exact ⟨kk, V', T', U', h1, h2, h3, h4, h5, h6, h7⟩

theorem e6t_edge_01' (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    EdgeStep (e6tCore hθ (badE6 θ)) ⟨1, by decide⟩ ⟨0, by decide⟩ ∅ :=
  edge_orbit hθ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    (EdgeVec.facts edgeVec_01) adj_01 (e6t_dirt hθ hq hFr) ∅ (by simp) (card_ge_three hq _)
    (e6t_hAk_01 hθ hq hcard)

theorem e6t_edge_10' (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2)
    (hdirt : DirtProp (e6tCore hθ (badE6 θ))) :
    EdgeStep (e6tCore hθ (badE6 θ)) ⟨0, by decide⟩ ⟨1, by decide⟩
      {⟨2, by decide⟩, ⟨3, by decide⟩} :=
  edge_orbit hθ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide)
    (EdgeVec.facts edgeVec_10) adj2_10 hdirt {⟨2, by decide⟩, ⟨3, by decide⟩}
    (by simp [Fin.ext_iff]) (card_ge_three hq _) (e6t_hAk_10 hθ hq hcard)

end CFSG.LeanEval.Ore.TwistedE6Core
