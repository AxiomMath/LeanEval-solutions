module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Restriction
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P2: a trivialising affine cover that is a pullback from a stage

Uses the stage diagram and its limit cone from `GlueB4P1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

/-- Every point of a scheme has an open neighbourhood on which a given Picard class dies. -/
theorem exists_mem_pullbackPicardHom_eq_zero (X : Scheme.{u}) (x : X.picardGroup) (p : X) :
    ∃ U : X.Opens, p ∈ U ∧ pullbackPicardHom U.ι x = 0 := by
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf x
  haveI : Stacks.Ample.IsInvertibleModule X L := hL
  obtain ⟨U, hpU, ⟨e⟩⟩ := Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X L p
  refine ⟨U, hpU, ?_⟩
  refine (pullbackPicardHom_picardClass U.ι L hL).trans
    ((pullbackPicardClass_eq_zero_iff U.ι L hL).2 ?_)
  exact ⟨Stacks.AlgebraicGeometry.ProjInvertibleLocus.pullbackIsoUnitOfOverIsoUnit U L e⟩

variable {k₁ : Type u} [Field k₁]

/-- **P2 (trivialising affine cover that is a pullback from a stage).**  For `X₀` qcqs over `k₁`,
`K/k₁` and `𝓛 ∈ Pic(X₀ ×_{k₁} K)`, there are a finitely generated `k₂ ⊆ K` and finitely many affine
opens `V i` of `X₀ ×_{k₁} k₂` covering it such that `𝓛` is trivial on each preimage
`(bcTower)⁻¹ V i ⊆ X₀ ×_{k₁} K`. -/
theorem exists_stage_trivialising_cover (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (𝓛 : (bc X₀ f₀ K).picardGroup) :
    ∃ (k₂ : IntermediateField k₁ K) (_ : k₂.FG) (ι : Type u) (_ : Finite ι)
      (V : ι → (bc X₀ f₀ k₂).Opens),
      (∀ i, IsAffineOpen (V i)) ∧ (⨆ i, V i) = ⊤ ∧
      ∀ i, pullbackPicardHom (bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i).ι 𝓛 = 0 := by
  classical
  haveI : ∀ {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M), IsAffineHom ((stageDiag K X₀ f₀).map g) :=
    fun g => stageDiag_map_isAffineHom K X₀ f₀ g
  haveI : ∀ L : (FGIF k₁ K)ᵒᵖ, CompactSpace ((stageDiag K X₀ f₀).obj L) :=
    fun L => stageDiag_compactSpace K X₀ f₀ L
  haveI : ∀ L : (FGIF k₁ K)ᵒᵖ, QuasiSeparatedSpace ((stageDiag K X₀ f₀).obj L) :=
    fun L => stageDiag_quasiSeparatedSpace K X₀ f₀ L
  -- a trivialising affine neighbourhood of each point
  have hex : ∀ p : bc X₀ f₀ K, ∃ W : (bc X₀ f₀ K).Opens, p ∈ W ∧ IsAffineOpen W ∧
      pullbackPicardHom (Scheme.Opens.ι W) 𝓛 = 0 := by
    intro p
    obtain ⟨U, hpU, hU⟩ := exists_mem_pullbackPicardHom_eq_zero _ 𝓛 p
    obtain ⟨W, hW, hpW, hle⟩ :=
      Opens.isBasis_iff_nbhd.1 (Scheme.isBasis_affineOpens (bc X₀ f₀ K)) hpU
    refine ⟨W, hpW, hW, ?_⟩
    have : Scheme.Opens.ι W = Scheme.homOfLE _ hle ≫ Scheme.Opens.ι U :=
      (Scheme.homOfLE_ι _ hle).symm
    rw [this, pullbackPicardHom_comp_apply, hU, map_zero]
  choose W hpW hWaff hW0 using hex
  have hcov : IsOpenCover W := by
    rw [IsOpenCover, eq_top_iff]
    intro p _
    exact Opens.mem_iSup.2 ⟨p, hpW p⟩
  obtain ⟨i, s, V, hV, hVaff⟩ := Scheme.exists_isOpenCover_and_isAffine
    (stageDiag K X₀ f₀) (stageCone K X₀ f₀) (stageConeIsLimit K X₀ f₀) W hcov hWaff
  refine ⟨i.unop.1, i.unop.2, s, inferInstance, V, fun j => (hVaff j).1, hV, fun j => ?_⟩
  have h1 : bcTower X₀ f₀ i.unop.1 K ⁻¹ᵁ V j = W j.1 := (hVaff j).2.symm
  rw [h1]
  exact hW0 _

end KLOS.Descent.Glue

end
