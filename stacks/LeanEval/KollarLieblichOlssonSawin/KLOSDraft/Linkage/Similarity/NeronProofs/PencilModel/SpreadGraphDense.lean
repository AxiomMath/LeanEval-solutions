module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphDenseAux

set_option maxSynthPendingDepth 3

/-!
# `Γ ⟶ 𝔸¹_K` is dominant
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

/-- **`Γ ⟶ 𝔸¹_K` is dominant**, i.e. the pencil parameter `t = -s₀/s₁` is a nonconstant rational
function on `S`.

Math.  The image of the irreducible proper `Γ` is closed and irreducible; if it were not all of
`𝔸¹_K` it would be a closed point or empty, so `t ∈ K(S)` would be algebraic over `K`, hence
`t = c ∈ K` by `NPVar.algClosed`, i.e. `s₀ = -c s₁`, and all members `Z(s₀ + u s₁) = Z(s₁)`
would coincide for `u ≠ c` while `Z(s₀ + c s₁) = S`, contradicting `hG`/`hBirr`/`hbase`
(the members over `u ∈ G` are integral curves, the base locus `Z(s₀) ∩ Z(s₁)` is finite). -/
theorem graphToLine_denseRange (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    DenseRange (graphToLine L s₀ s₁ gS).base := by
  haveI := H.hS.charZero
  haveI := graphZ_isIntegral H
  haveI := graphToLine_isProper_aux (L := L) (s₀ := s₀) (s₁ := s₁) H.hS
  set f := graphToLine L s₀ s₁ gS with hf
  have hclosed : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hirr : IsIrreducible (Set.range f.base) := by
    have := (IrreducibleSpace.isIrreducible_univ (graphZ L s₀ s₁)).image f.base
      f.base.hom.continuous.continuousOn
    rwa [Set.image_univ] at this
  have hGinf : G.Infinite := by
    intro hfin
    have : (Set.univ : Set K).Finite := by
      simpa using hfin.union H.hGcof
    exact Set.infinite_univ this
  obtain ⟨u, hu, v, hv, huv⟩ := hGinf.nontrivial
  have key : ∀ u ∈ G, ∃ (w : graphZ L s₀ s₁) (q : Spec (.of K)),
      f.base w = (ratLine K u).base q := by
    intro u hu
    obtain ⟨hI, -, -, -⟩ := H.hG u hu
    obtain ⟨x0⟩ := hI.nonempty
    refine exists_graphPt_over u
      ((Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι.base x0) ?_
    rw [← range_zeroSchemeOfSection]
    exact ⟨x0, rfl⟩
  obtain ⟨w, q, hw⟩ := key u hu
  obtain ⟨w', q', hw'⟩ := key v hv
  have hR : Set.range f.base = Set.univ :=
    eq_univ_of_closed_irreducible_two_points hclosed hirr (a := (ratLine K u).base q)
      (b := (ratLine K v).base q') ⟨w, hw⟩ ⟨w', hw'⟩ (ratLine_base_ne huv q q')
  show Dense (Set.range f.base)
  rw [hR]
  exact dense_univ

end KLOS.Lsim

end
