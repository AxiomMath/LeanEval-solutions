module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV

set_option maxSynthPendingDepth 3

/-!
# `EtaFibreHtPts`: points of `W` over a base point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

/-- Points of `𝔸¹_S` over a point `x` of `S` and a point `θ` of `𝔸¹_K`. -/
theorem exists_pt_line (x : S) (θ : 𝔸(PUnit.{u+1}; Spec (.of K))) :
    ∃ y : 𝔸(PUnit.{u+1}; S), lineToBase S y = x ∧ AffineSpace.map PUnit.{u+1} gS y = θ := by
  have hP := AffineSpace.isPullback_map (n := PUnit.{u+1}) gS
  have hxθ : gS x = (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) θ := Subsingleton.elim _ _
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) (g := gS) θ x hxθ.symm
  set y := hP.isoPullback.inv z with hy
  have hz : hP.isoPullback.hom y = z := by rw [hy, ← Scheme.Hom.comp_apply]; simp
  refine ⟨y, ?_, ?_⟩
  · have := congrArg (fun f => f y) (hP.isoPullback_hom_snd)
    simp only [Scheme.Hom.comp_apply] at this
    rw [hz] at this
    exact this.symm.trans hz2
  · have := congrArg (fun f => f y) (hP.isoPullback_hom_fst)
    simp only [Scheme.Hom.comp_apply] at this
    rw [hz] at this
    exact this.symm.trans hz1

/-- A point of `𝔸¹_S` over a common zero of `s₀, s₁` lies on the graph closure. -/
theorem mem_zeroSetOf_graphSec {y : 𝔸(PUnit.{u+1}; S)} (h0 : lineToBase S y ∈ zeroSetOf L s₀)
    (h1 : lineToBase S y ∈ zeroSetOf L s₁) :
    y ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) := by
  unfold zeroSetOf at *
  rw [Set.mem_compl_iff] at *
  intro hy
  unfold graphSec at hy
  rcases Stacks.Ample.nonvanishingLocus_add_subset _ _ _ hy with h | h
  · apply h0
    rw [resSec_eq_pullbackGlobalSections] at h
    have := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
      (lineToBase S) L s₀
    exact (this.symm ▸ h : y ∈ _)
  · apply h1
    have h' := Stacks.Ample.nonvanishingLocus_smul_subset _ _ _ h
    rw [resSec_eq_pullbackGlobalSections] at h'
    have := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
      (lineToBase S) L s₁
    exact (this.symm ▸ h' : y ∈ _)

/-- Every point of `𝔸¹_S` over a common zero of `s₀, s₁` lies in the image of `Γ`. -/
theorem exists_pt_graphZ {y : 𝔸(PUnit.{u+1}; S)} (h0 : lineToBase S y ∈ zeroSetOf L s₀)
    (h1 : lineToBase S y ∈ zeroSetOf L s₁) : ∃ g : graphZ L s₀ s₁, graphIotaV L s₀ s₁ g = y := by
  have hy := mem_zeroSetOf_graphSec h0 h1
  rw [zeroSetOf_eq_supportSet', Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hy
  have := (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).range_subschemeι
  have hy' : y ∈ Set.range (graphIotaV L s₀ s₁) := by
    rw [graphIotaV, this]; exact hy
  exact hy'

/-- Points of `W = Γ|_{U₀}` over a common zero `x` of `s₀, s₁` and any point of `U₀`. -/
theorem exists_pt_graphOver (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) {x : S}
    (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁)
    {θ : 𝔸(PUnit.{u+1}; Spec (.of K))} (hθ : θ ∈ Uo) :
    ∃ w : graphOver L s₀ s₁ gS Uo, graphOverToS L s₀ s₁ gS Uo w = x ∧
      graphOverToLine L s₀ s₁ gS Uo w = θ := by
  obtain ⟨y, hy1, hy2⟩ := exists_pt_line (gS := gS) x θ
  obtain ⟨g, hg⟩ := exists_pt_graphZ (L := L) (s₀ := s₀) (s₁ := s₁) (hy1 ▸ h0) (hy1 ▸ h1)
  have hgl : graphToLine L s₀ s₁ gS g = θ := by
    rw [← hy2, ← hg]; rfl
  have hmem : g ∈ (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo) := by
    show graphToLine L s₀ s₁ gS g ∈ Uo
    rw [hgl]; exact hθ
  refine ⟨⟨g, hmem⟩, ?_, ?_⟩
  · show graphToS L s₀ s₁ g = x
    rw [← hy1, ← hg]; rfl
  · exact hgl

end

end KLOS.Lsim

end
