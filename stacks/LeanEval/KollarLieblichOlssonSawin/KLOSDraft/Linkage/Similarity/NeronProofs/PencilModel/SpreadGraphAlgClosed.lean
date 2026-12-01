module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinData
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphAlgClosedAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV

set_option maxSynthPendingDepth 3

/-!
# `K` is algebraically closed in the global functions of `Γ`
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

/-- `s₁` does not vanish identically. -/
theorem nonvanishingLocus_s₁_nonempty (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    (Stacks.Ample.nonvanishingLocus L s₁).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨j, u, hju⟩ := H.hBirr
  have hz1 : ∀ x : S, x ∉ Stacks.Ample.nonvanishingLocus L s₁ := fun x h => by
    rw [hne] at h; exact h
  have hy : (B j).1 ∈ Set.range p := by
    have h0 : (B j).1 ∈ closure {(B j).1} := subset_closure rfl
    rw [hju] at h0
    have h1 : (B j).1 ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
      refine ⟨?_, hz1 _⟩
      exact mem_zeroSetOf_of_add_smul L s₀ s₁ _ _ h0 (hz1 _)
    rw [H.hbase] at h1
    exact h1
  obtain ⟨i, hi⟩ := hy
  apply not_isClosed_codimOne H.hS H.hdim (B j)
  rw [← hi]
  exact H.hpc i

/-- **`K` is algebraically closed in the global functions of `Γ`.**  An element of `Γ(Γ, ⊤)`
algebraic over `K` (for the structure map `K ⟶ Γ(Γ, ⊤)` of `Γ ⟶ S ⟶ Spec K`) lies in `K`.

Math.  As `Γ` is integral, `Γ(Γ, ⊤) ↪ K(Γ)`, and `π₁ : Γ ⟶ S` is birational (an isomorphism over
`s₁ ≠ 0`, `exists_isIso_graphZ_restrict`), so `K(Γ) ≅ K(S)` as `K`-algebras; now apply
`NPVar.algClosed`. -/
theorem graphZ_algClosed (H : PencilHyp gS L s₀ s₁ r p V G J B) (b : Γ(graphZ L s₀ s₁, ⊤))
    (hb : ∃ q : K[X], q ≠ 0 ∧
      q.eval₂ (fRing (graphToS L s₀ s₁ ≫ gS)).hom b = 0) :
    ∃ c : K, (fRing (graphToS L s₀ s₁ ≫ gS)).hom c = b := by
  haveI := H.hS.irreducible
  haveI : IsIntegral S := H.hS.isIntegral
  haveI := graphZ_isIntegral H
  let U : S.Opens := Stacks.NonvanishingOpen.nonvanishingOpen S L s₁
  have hUz : ∀ x ∈ U, x ∉ zeroSetOf L s₁ := fun y hy hy' => hy' hy
  obtain ⟨x0, hx0⟩ := nonvanishingLocus_s₁_nonempty H
  have hsurj : ∀ x ∈ U, ∃ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = x := by
    intro x hx
    obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁) U hUz
    haveI := hg'
    obtain ⟨t, ht⟩ := g'.surjective ⟨x, hx⟩
    refine ⟨(graphToS L s₀ s₁ ⁻¹ᵁ U).ι.base t, ?_⟩
    have h1 := congrArg (fun f => f.base t) hcomm
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h1
    rw [h1, ht]; rfl
  have hξU : (graphToS L s₀ s₁).base (genericPoint (graphZ L s₀ s₁)) ∈ U := by
    obtain ⟨w, hw⟩ := hsurj x0 hx0
    have : genericPoint (graphZ L s₀ s₁) ⤳ w := genericPoint_specializes w
    have h2 := (this.map (graphToS L s₀ s₁).base.hom.continuous)
    exact h2.mem_open U.isOpen (by rw [← hw] at hx0; exact hx0) 
  have hξ : (graphToS L s₀ s₁).base (genericPoint (graphZ L s₀ s₁)) = genericPoint S := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec S)
    show closure _ = _
    have hUC : (U : Set S) ⊆ closure {(graphToS L s₀ s₁).base (genericPoint (graphZ L s₀ s₁))} := by
      intro x hx
      obtain ⟨w, hw⟩ := hsurj x hx
      rw [← hw, ← specializes_iff_mem_closure]
      exact (genericPoint_specializes w).map (graphToS L s₀ s₁).base.hom.continuous
    have hd : Dense (U : Set S) := U.isOpen.dense ⟨x0, hx0⟩
    have := closure_minimal hUC isClosed_closure
    rw [hd.closure_eq] at this
    exact Set.univ_subset_iff.1 this
  haveI := isIso_stalkMap_graphToS (L := L) (s₀ := s₀) (s₁ := s₁) U hUz
    (genericPoint (graphZ L s₀ s₁)) hξU
  exact algClosed_of_generic gS (graphToS L s₀ s₁) hξ H.hS.algClosed b hb

end KLOS.Lsim

end
