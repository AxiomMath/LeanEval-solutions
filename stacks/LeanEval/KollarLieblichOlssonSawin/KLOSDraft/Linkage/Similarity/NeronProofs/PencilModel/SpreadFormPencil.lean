module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp

set_option maxSynthPendingDepth 3

/-!
# No member of the pencil contains the generic point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- **No member of the pencil contains the generic point of `S`**: if the generic point lies in
`Z(s₀ + c s₁)` for some `c ∈ K` then `Z(s₀ + c s₁) = S`, so for `u ∈ G`, `u ≠ c`, the member
`C_u = Z(s₀ + u s₁) = Z(s₁) = Z(s₀) ∩ Z(s₁)` is a finite set of closed points, which contradicts
`hG` (`C_u` is integral and smooth of relative dimension one). -/
theorem false_of_generic_mem_pencil (H : PencilHyp gS L s₀ s₁ r p V G J B) (c : K) (x : S)
    (hx : closure ({x} : Set S) = Set.univ) (hxc : x ∈ zeroSetOf L (pencilSec L s₀ s₁ c gS)) :
    False := by
  haveI := H.hS.charZero
  have hclosed : IsClosed (zeroSetOf L (pencilSec L s₀ s₁ c gS)) := by
    unfold zeroSetOf
    rw [isClosed_compl_iff]
    haveI : Stacks.Ample.IsInvertibleModule S L := inferInstance
    exact Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L _
  have hall : zeroSetOf L (pencilSec L s₀ s₁ c gS) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hx, ← hclosed.closure_eq]
    exact closure_mono (by simpa using hxc)
  obtain ⟨u, hu, huc⟩ : ∃ u ∈ G, u ≠ c := by
    by_contra hne
    push Not at hne
    have h1 : (Set.univ : Set K) ⊆ Gᶜ ∪ {c} := by
      intro a _
      by_contra h
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, not_or,
        not_not] at h
      exact h.2 (hne a h.1)
    haveI := Set.finite_univ_iff.1 ((H.hGcof.union (Set.finite_singleton c)).subset h1)
    exact _root_.not_finite K
  obtain ⟨hInt, -, hSm, -⟩ := H.hG u hu
  haveI := hInt
  set ι := (pencilZ L s₀ s₁ u gS).subschemeι with hι
  have hrange : ∀ m : pencilMember L s₀ s₁ u gS, ∃ i, ι.base m = p i := by
    intro m
    have hm : ι.base m ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS) := by
      rw [← range_zeroSchemeOfSection]; exact ⟨m, rfl⟩
    have hc : ι.base m ∈ zeroSetOf L (pencilSec L s₀ s₁ c gS) := hall ▸ Set.mem_univ _
    have h1 : ι.base m ∈ zeroSetOf L s₁ := by
      intro hnv
      have hunit : IsUnit (algebraMapΓ gS (c - u)) :=
        (Ne.isUnit (sub_ne_zero.2 huc.symm)).map (algebraMapΓ gS)
      have h2 := notMem_basicOpen_sub_of_zero L s₀ s₁ (algebraMapΓ gS c) (algebraMapΓ gS u)
        (ι.base m) hnv (by simpa [zeroSetOf, pencilSec] using hc)
        (by simpa [zeroSetOf, pencilSec] using hm)
      rw [← map_sub, Scheme.basicOpen_of_isUnit _ hunit] at h2
      exact h2 trivial
    have h0 : ι.base m ∈ zeroSetOf L s₀ :=
      mem_zeroSetOf_of_add_smul L s₀ s₁ (algebraMapΓ gS c) _
        (by simpa [zeroSetOf, pencilSec] using hc) h1
    have : ι.base m ∈ Set.range p := H.hbase ▸ ⟨h0, h1⟩
    exact this.imp fun i hi => hi.symm
  have hinj : Function.Injective ι.base := ι.isEmbedding.injective
  refine not_smoothOfRelativeDimension_one_of_subsingleton (f := ι ≫ gS) ?_ hSm
  intro a b
  obtain ⟨i, hi⟩ := hrange (genericPoint (pencilMember L s₀ s₁ u gS))
  have key : ∀ m, ι.base m = p i := by
    intro m
    have hsp : genericPoint (pencilMember L s₀ s₁ u gS) ⤳ m := genericPoint_specializes m
    have h3 := hsp.map ι.base.hom.continuous
    rw [hi, specializes_iff_mem_closure, (H.hpc i).closure_eq] at h3
    exact h3
  exact hinj ((key a).trans (key b).symm)

end KLOS.Lsim

end
