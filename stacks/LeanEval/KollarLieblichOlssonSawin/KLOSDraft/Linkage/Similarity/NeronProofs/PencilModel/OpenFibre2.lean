module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitnessCoh

set_option maxSynthPendingDepth 3

/-!
# `OpenFibre2`: points of `W` over a base point specialise from some `η_i`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- **The generic point of `W` does not lie over a base point.**  (If it did, `W ⟶ S` would map
into the closed point `p_i`, so every codimension-one point of `W` would lie over `range p` and be one
of the finitely many `η_j` (`only_p`); but `W` is smooth of relative dimension 1 over the open
`U₀ ⊆ 𝔸¹_K`, with infinitely many codimension-one points.) -/
theorem GraphModel.genericPoint_notMem_range (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η)
    (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p) :
    graphOverToS L s₀ s₁ gS P.Uo (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ Set.range p := by
  rintro ⟨i, hi⟩
  -- everything in `W` lies over the closed point `p i`
  have hall : ∀ w, graphOverToS L s₀ s₁ gS P.Uo w = p i := by
    intro w
    have h1 : genericPoint (graphOver L s₀ s₁ gS P.Uo) ⤳ w := (genericPoint_spec _).specializes trivial
    have h2 := h1.map (graphOverToS L s₀ s₁ gS P.Uo).continuous
    rw [← hi] at h2
    have h3 : graphOverToS L s₀ s₁ gS P.Uo w ∈ closure {p i} := by
      rw [← specializes_iff_mem_closure]; exact h2
    rw [(hpc i).closure_eq] at h3
    exact h3
  obtain ⟨u⟩ := ratPt_nonempty P
  have hu := hG _ (P.par_mem u)
  haveI := hu.1
  haveI := hu.2.1
  haveI := hu.2.2.1
  -- `ψW u` composed with the projection is the inclusion of the member
  have hcomp : P.ψW u ≫ graphOverToS L s₀ s₁ gS P.Uo = (pencilZ L s₀ s₁ (P.par u) gS).subschemeι := by
    have h1 : P.ψW u ≫ graphOverToS L s₀ s₁ gS P.Uo = P.ψ u ≫ P.π₁ ≫ V.ι := by
      rw [GraphModel.ψW, Category.assoc, ← P.π₁_e]
    rw [h1, ← Category.assoc, P.ψ_π₁, memberToV, IsOpenImmersion.lift_fac]
  have hpt : ∀ q, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι q = p i := by
    intro q
    rw [← hall (P.ψW u q), ← hcomp]; rfl
  obtain ⟨q⟩ := (inferInstance : Nonempty (pencilMember L s₀ s₁ (P.par u) gS))
  have hcl : IsClosed ({q} : Set (pencilMember L s₀ s₁ (P.par u) gS)) := by
    have hemb := (pencilZ L s₀ s₁ (P.par u) gS).subschemeι.isClosedEmbedding
    rw [hemb.isClosed_iff_image_isClosed, Set.image_singleton, hpt q]
    exact hpc i
  have hc1 := coheight_eq_one_of_smooth_closed ((pencilZ L s₀ s₁ (P.par u) gS).subschemeι ≫ gS) q hcl
  have hnm : ¬ IsMax q := by
    intro hm
    rw [← Order.coheight_eq_zero] at hm
    rw [hm] at hc1
    exact absurd hc1 (by simp)
  obtain ⟨y, hy⟩ := not_isMax_iff.1 hnm
  have hyq : y = q := (pencilZ L s₀ s₁ (P.par u) gS).subschemeι.isClosedEmbedding.injective
    ((hpt y).trans (hpt q).symm)
  exact hy.ne (hyq.symm)

/-- A point of `W` over a base point is a specialisation of some `η_i`. -/
theorem GraphModel.exists_eta_specializes (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η)
    (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (w : graphOver L s₀ s₁ gS P.Uo) (hw : graphOverToS L s₀ s₁ gS P.Uo w ∈ Set.range p) :
    ∃ i, (η i).1 ⤳ w := by
  obtain ⟨i, hi⟩ := hw
  have hb : graphOverToS L s₀ s₁ gS P.Uo w ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
    rw [hbase]; exact ⟨i, hi⟩
  obtain ⟨g, hg1, hg2⟩ := exists_generic_fibre (L := L) (s₀ := s₀) (s₁ := s₁) (gS := gS) P.Uo w
    hb.1 hb.2
  refine ⟨i, ?_⟩
  have hηi : graphOverToS L s₀ s₁ gS P.Uo (η i).1 = graphOverToS L s₀ s₁ gS P.Uo w := by
    rw [hη.over_p i, hi]
  have hgη : g ⤳ (η i).1 := hg2 _ hηi
  by_cases heq : g = (η i).1
  · rw [← heq]; exact hg2 w rfl
  · exfalso
    have hlt : (η i).1 < g := lt_of_le_not_ge hgη (fun h => heq (Specializes.antisymm hgη h).eq)
    have h1 := Order.coheight_add_one_le hlt
    rw [(η i).2] at h1
    have h0 : Order.coheight g = 0 := by
      have : Order.coheight g + 1 ≤ 0 + 1 := by simpa using h1
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).1 this) bot_le
    have hmax : IsMax g := Order.coheight_eq_zero.1 h0
    have hgen : g = genericPoint (graphOver L s₀ s₁ gS P.Uo) := by
      have h2 : genericPoint (graphOver L s₀ s₁ gS P.Uo) ⤳ g := (genericPoint_spec _).specializes trivial
      have h3 : g ≤ genericPoint (graphOver L s₀ s₁ gS P.Uo) := h2
      have h4 : genericPoint (graphOver L s₀ s₁ gS P.Uo) ≤ g := hmax h3
      exact (Specializes.antisymm h4 h2).eq
    apply P.genericPoint_notMem_range η hη hpc hbase
    rw [← hgen, hg1, ← hi]
    exact ⟨i, rfl⟩

end

end KLOS.Lsim

end
