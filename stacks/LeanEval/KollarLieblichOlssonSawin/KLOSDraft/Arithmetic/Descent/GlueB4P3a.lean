module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aMain

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: injectivity half of Pic spreading

`exists_stage_pic_eq`: two classes of `Pic(X₀ ×_{k₁} k₂)` that agree over `K` agree over a larger
finitely generated stage.  Reduced (group homomorphism) to a class `M` with trivial pullback to
`K`, see `exists_stage_pic_zero`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

variable {k₁ : Type u} [Field k₁]

/-- **P3a, kernel version.** A class on a stage with trivial pullback to `K` has trivial pullback
to a larger finitely generated stage. -/
theorem exists_stage_pic_zero (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (M : (bc X₀ f₀ k₂).picardGroup)
    (h : pullbackPicardHom (bcTower X₀ f₀ k₂ K) M = 0) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG),
      pullbackPicardHom (bcMap X₀ f₀ (IntermediateField.inclusion hk)) M = 0 := by
  haveI : ∀ {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M), IsAffineHom ((stageDiag K X₀ f₀).map g) :=
    fun g => stageDiag_map_isAffineHom K X₀ f₀ g
  haveI : ∀ L : (FGIF k₁ K)ᵒᵖ, CompactSpace ((stageDiag K X₀ f₀).obj L) :=
    fun L => stageDiag_compactSpace K X₀ f₀ L
  haveI : ∀ L : (FGIF k₁ K)ᵒᵖ, QuasiSeparatedSpace ((stageDiag K X₀ f₀).obj L) :=
    fun L => stageDiag_quasiSeparatedSpace K X₀ f₀ L
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq (bc X₀ f₀ k₂).presheaf
    (bc X₀ f₀ k₂).ringCatIsSheaf M
  haveI : IsInvertible (bc X₀ f₀ k₂).presheaf
    (structureSheafRing (bc X₀ f₀ k₂).toRingedSpace).property L := hL
  have h' := (pullbackPicardClass_eq_zero_iff (bcTower X₀ f₀ k₂ K) L hL).1
    ((pullbackPicardHom_picardClass (bcTower X₀ f₀ k₂ K) L hL).symm.trans h)
  haveI : IsInvertible ((stageDiag K X₀ f₀).obj (Opposite.op ⟨k₂, hk₂⟩)).presheaf
    (structureSheafRing ((stageDiag K X₀ f₀).obj (Opposite.op ⟨k₂, hk₂⟩)).toRingedSpace).property
    L := hL
  obtain ⟨j, f, hf⟩ := exists_stage_pullback_iso_unit
    (fun {a b} f g => Subsingleton.elim f g) (stageDiag K X₀ f₀) (stageCone K X₀ f₀)
    (stageConeIsLimit K X₀ f₀) (Opposite.op ⟨k₂, hk₂⟩) L h'
  refine ⟨j.unop.1, leOfHom f.unop, j.unop.2, ?_⟩
  exact (pullbackPicardHom_picardClass _ L hL).trans
    ((pullbackPicardClass_eq_zero_iff _ L hL).2 hf)

theorem exists_stage_pic_eq (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (𝓛₀ 𝓛₁ : (bc X₀ f₀ k₂).picardGroup)
    (h : pullbackPicardHom (bcTower X₀ f₀ k₂ K) 𝓛₀ = pullbackPicardHom (bcTower X₀ f₀ k₂ K) 𝓛₁) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG),
      pullbackPicardHom (bcMap X₀ f₀ (IntermediateField.inclusion hk)) 𝓛₀ =
        pullbackPicardHom (bcMap X₀ f₀ (IntermediateField.inclusion hk)) 𝓛₁ := by
  obtain ⟨k₃, hk, hfg, h3⟩ := exists_stage_pic_zero X₀ f₀ K k₂ hk₂ (𝓛₀ - 𝓛₁)
    (by rw [map_sub, h, sub_self])
  exact ⟨k₃, hk, hfg, by rwa [map_sub, sub_eq_zero] at h3⟩

end KLOS.Descent.Glue

end
