module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinData
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphDense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphAlgClosed

set_option maxSynthPendingDepth 3

/-!
# Geometric facts about `Γ ⟶ 𝔸¹_K` feeding `exists_stein_data`

Here `Γ = graphZ`, `π = graphToLine : Γ ⟶ 𝔸¹_K`, and `f = π ≫ (lineIso K).hom : Γ ⟶ Spec K[t]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- `Γ ⟶ 𝔸¹_K` is proper: `Γ` is a closed subscheme of `𝔸¹_S`, which is proper over `𝔸¹_K`. -/
theorem graphToLine_isProper (hS : NPVar S K gS) : IsProper (graphToLine L s₀ s₁ gS) := by
  haveI : IsProper gS := hS.isProper
  haveI : IsProper (AffineSpace.map PUnit.{u+1} gS) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip ‹IsProper gS›
  unfold graphToLine
  infer_instance

section Transport

variable {X Y Y' T : Scheme.{u}}

/-- Pulling back along an isomorphism of the base does not change the underlying space. -/
theorem connectedSpace_pullback_comp_iso (g : X ⟶ Y) (e : Y ≅ Y') (y : T ⟶ Y) :
    ConnectedSpace (pullback (g ≫ e.hom) (y ≫ e.hom) : Scheme.{u}) ↔
      ConnectedSpace (pullback g y : Scheme.{u}) := by
  have h1 : IsPullback (pullback.fst g y) (pullback.snd g y) g y := IsPullback.of_hasPullback g y
  have h2 : IsPullback (𝟙 X) g (g ≫ e.hom) e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h3 := h1.paste_horiz h2
  rw [Category.comp_id] at h3
  exact (h3.isoPullback.hom.homeomorph.connectedSpace_iff).symm

/-- The fibre of `g ≫ e` over `e z` has the same underlying space as the fibre of `g` over `z`. -/
theorem connectedSpace_fiber_comp_iso (g : X ⟶ Y) (e : Y ≅ Y') (z : Y) :
    ConnectedSpace ((g ≫ e.hom).fiber (e.hom z)) ↔ ConnectedSpace (g.fiber z) := by
  have hset : Set.preimage (g ≫ e.hom) {e.hom z} = Set.preimage g {z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Scheme.Hom.comp_apply]
    exact (Scheme.homeoOfIso e).injective.eq_iff
  rw [((g ≫ e.hom).fiberHomeo (e.hom z)).connectedSpace_iff, (g.fiberHomeo z).connectedSpace_iff]
  rw [hset]

end Transport

/-! ### The ring map `K[t] ⟶ Γ(Γ, ⊤)` and the structure map `K ⟶ Γ(Γ, ⊤)` -/

/-- `π ≫ (𝔸¹_K ⟶ Spec K) = π₁ ≫ gS`. -/
theorem graphToLine_comp_toSpec :
    graphToLine L s₀ s₁ gS ≫ Line.toSpec K = graphToS L s₀ s₁ ≫ gS := by
  unfold graphToLine graphToS
  rw [Category.assoc, Line.toSpec, AffineSpace.map_over]
  rfl

/-- The morphism `Γ ⟶ Spec K[t]`. -/
abbrev graphToSpecPoly (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) :
    graphZ L s₀ s₁ ⟶ Spec (.of K[X]) :=
  graphToLine L s₀ s₁ gS ≫ (lineIso K).hom

theorem graphToSpecPoly_comp :
    graphToSpecPoly L s₀ s₁ gS ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
      graphToS L s₀ s₁ ≫ gS := by
  have h := lineIso_inv_toSpec K
  rw [← graphToLine_comp_toSpec, ← h]
  simp [graphToSpecPoly]

/-- The composite `K ⟶ K[t] ⟶ Γ(Γ, ⊤)` is the structure map of `Γ ⟶ S ⟶ Spec K`. -/
theorem fRing_graphToSpecPoly_comp :
    CommRingCat.ofHom (algebraMap K K[X]) ≫ fRing (graphToSpecPoly L s₀ s₁ gS) =
      fRing (graphToS L s₀ s₁ ≫ gS) := by
  rw [← graphToSpecPoly_comp, fRing_comp_specMap]

/-! ### The proved geometric inputs -/

/-- **The abstract Stein data for `Γ ⟶ Spec K[t]`** (`exists_stein_data_aux`) applied to the pencil
graph. -/
theorem exists_stein_data_graph (H : PencilHyp gS L s₀ s₁ r p V G J B)
    (hdisc : ∃ (E : Type u) (_ : Field E) (y : Spec (.of E) ⟶ Spec (.of K[X])),
      ¬ ConnectedSpace (pullback (graphToSpecPoly L s₀ s₁ gS) y : Scheme.{u})) :
    ∃ g : K[X][X], g.IsPrimitive ∧ 2 ≤ g.natDegree ∧
      Irreducible (g.map (algebraMap K[X] (RatFunc K))) ∧ (¬ ∃ g₀ : K[X], g = g₀.map C) ∧
      ∃ F : Finset K[X], ∀ (P : K[X]) (hP : Irreducible P), P.Monic → P ∉ F →
        (∃ a : K[X], P ∣ g.eval a) →
          ¬ ConnectedSpace ((graphToSpecPoly L s₀ s₁ gS).fiber (closedPt P hP)) := by
  haveI := H.hS.charZero
  haveI := graphZ_isIntegral H
  haveI : IsProper (graphToSpecPoly L s₀ s₁ gS) := by
    haveI := graphToLine_isProper (L := L) (s₀ := s₀) (s₁ := s₁) H.hS
    unfold graphToSpecPoly
    infer_instance
  refine exists_stein_data_aux (graphToSpecPoly L s₀ s₁ gS) ?_ ?_ hdisc
  · refine injective_fRing_of_denseRange _ ?_
    have h1 := graphToLine_denseRange H
    have h2 : DenseRange (lineIso K).hom.base :=
      (Scheme.homeoOfIso (lineIso K)).surjective.denseRange
    exact h2.comp h1 (lineIso K).hom.base.hom.continuous
  · intro b hb
    have e : (fRing (graphToS L s₀ s₁ ≫ gS)).hom = (fRing (graphToSpecPoly L s₀ s₁ gS)).hom.comp C := by
      rw [← fRing_graphToSpecPoly_comp]; rfl
    have := graphZ_algClosed H b
    rw [e] at this
    exact this hb

end KLOS.Lsim

end
