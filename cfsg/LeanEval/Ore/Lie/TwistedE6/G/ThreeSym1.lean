module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeSym0
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviRho
public import LeanEval.Ore.Lie.TwistedE6.G.Roots

/-!
# ²E₆: an element `n₀` with `n₀ X_β n₀⁻¹ = X_{-β}` (the longest Weyl element, `w₀ = -1` in `F₄`)

and its action on `RadN`, `NegRadN`, `G1N` and `ρ(SL₂)` at node `1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.ClassicalInvolution.ModelFacts CFSG.LeanEval.Ore.TrialityD4Core
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the word `(s₀ s₁ s₂ s₃)^6` -/
@[expose] def w0word : List (Fin (Tag.rank .F4)) :=
  (List.replicate 6 [(0 : Fin (Tag.rank .F4)), 1, 2, 3]).flatten

theorem actW_w0 : ∀ β, IsRoot .F4 β → actW w0word β = -β := by
  rw [forall_f4]; decide +kernel

theorem actW_w0_rev : ∀ β, IsRoot .F4 β → actW w0word.reverse β = -β := by
  rw [forall_f4]; decide +kernel

/-- `n` flips every root group -/
@[expose] def FlipP (n : fixedGroup k θ) : Prop :=
  ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, n * x * n⁻¹ ∈ twistedRootGroup k θ (-β)

theorem wt_negneg (i : Fin (Tag.rank .F4)) (β : Fin (Tag.rank .F4) → ℤ) :
    (-wtN i : (Fin (Tag.rank .F4) → ℤ) →+ ℤ) (-β) = wtN i β := by
  rw [AddMonoidHom.neg_apply, map_neg, neg_neg]

theorem wt_neg_neg (i : Fin (Tag.rank .F4)) (β : Fin (Tag.rank .F4) → ℤ) :
    wtN i (-β) = (-wtN i : (Fin (Tag.rank .F4) → ℤ) →+ ℤ) β := by
  rw [AddMonoidHom.neg_apply, map_neg]

theorem wt_negz (i : Fin (Tag.rank .F4)) (β : Fin (Tag.rank .F4) → ℤ) (h : wtN i β = 0) :
    (-wtN i : (Fin (Tag.rank .F4) → ℤ) →+ ℤ) β = 0 := by
  rw [AddMonoidHom.neg_apply, h, neg_zero]

include hθ in
theorem flipP_n0 : FlipP (Nw θ w0word) := fun β hβ x hx => by
  have := Nw_conj_mem hθ w0word hβ hx
  rwa [actW_w0 β hβ] at this

include hθ in
theorem flipP_n0_inv : FlipP (Nw θ w0word)⁻¹ := fun β hβ x hx => by
  have := Nw_inv_conj_mem hθ w0word hβ hx
  rw [actW_w0_rev β hβ] at this
  simpa using this

variable {n : fixedGroup k θ}

theorem FlipP.rad (hn : FlipP n) (i : Fin (Tag.rank .F4)) (m : ℤ) {y : fixedGroup k θ}
    (hy : y ∈ RadN k θ i m) : n * y * n⁻¹ ∈ NegRadN k θ i m := by
  have key : RadN k θ i m ≤ (NegRadN k θ i m).comap (MulAut.conj n).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    obtain ⟨hβr, hm⟩ := hβ
    have hr : IsRoot .F4 β := (mem_roots_iff k θ).1 hβr
    refine Layer.mem_Fil _ _ _ (β := -β) ((mem_roots_iff k θ).2 (CFSG.LieType.Chevalley.IsRoot.neg hr)) ?_ (hn β hr x hx)
    exact le_of_le_of_eq hm (wt_negneg i β).symm
  exact key hy

theorem FlipP.negRad (hn : FlipP n) (i : Fin (Tag.rank .F4)) (m : ℤ) {y : fixedGroup k θ}
    (hy : y ∈ NegRadN k θ i m) : n * y * n⁻¹ ∈ RadN k θ i m := by
  have key : NegRadN k θ i m ≤ (RadN k θ i m).comap (MulAut.conj n).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    obtain ⟨hβr, hm⟩ := hβ
    have hr : IsRoot .F4 β := (mem_roots_iff k θ).1 hβr
    refine Layer.mem_Fil _ _ _ (β := -β) ((mem_roots_iff k θ).2 (CFSG.LieType.Chevalley.IsRoot.neg hr)) ?_ (hn β hr x hx)
    exact le_of_le_of_eq hm (wt_neg_neg i β).symm
  exact key hy

theorem FlipP.g1 (hn : FlipP n) (i : Fin (Tag.rank .F4)) {y : fixedGroup k θ}
    (hy : y ∈ G1N k θ i) : n * y * n⁻¹ ∈ G1N k θ i := by
  have key : G1N k θ i ≤ (G1N k θ i).comap (MulAut.conj n).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    obtain ⟨hβr, hm⟩ := hβ
    have hr : IsRoot .F4 β := (mem_roots_iff k θ).1 hβr
    refine (le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
      twistedRootGroup k θ β) (-β) ⟨(mem_roots_iff k θ).2 (CFSG.LieType.Chevalley.IsRoot.neg hr), ?_⟩ le_rfl) ?_
    · have : wtN i β = 0 := hm
      exact (wt_neg_neg i β).trans (wt_negz i β this)
    · exact hn β hr x hx
  exact key hy

end CFSG.LeanEval.Ore.TwistedE6Core
