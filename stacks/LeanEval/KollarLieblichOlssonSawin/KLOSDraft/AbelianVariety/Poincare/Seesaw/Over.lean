module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SquareInput
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Global

set_option maxSynthPendingDepth 3

/-!
# Seesaw for `Λ(M)` on an abelian variety: `Λ(M)` is trivial when `M` is translation invariant
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **`Λ(M)` is trivial for translation invariant `M`** (seesaw): `[φ^*Λ(M)] = 0` for every
`φ : S ⟶ Y × Y`. -/
theorem LineBundle.lam_eq_zero_of_translation [IsAlgClosed L] (Y : Ob L) [GrpObj Y]
    [IsCommMonObj Y] [IsAbelianVariety L Y] (M : LineBundle Y)
    (h : ∀ y : 𝟙_ (Ob L) ⟶ Y, M.pbClass (translation Y y) = M.cls)
    {S : Ob L} (φ : S ⟶ Y ⊗ Y) : Poincare.lam M.M M.inv φ = 0 := by
  obtain ⟨Λ, hΛ, hlam⟩ := Poincare.exists_lambda M.M M.inv (A := Y)
  have hfib : ∀ (z : Spec (.of L) ⟶ Y.left) (hz : z ≫ Y.hom = 𝟙 _),
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (𝟙 Y.left) (Y.hom ≫ z) (by rw [Category.assoc, hz]; simp))).obj Λ ≅
          SheafOfModules.unit _) := by
    intro z hz
    let y : 𝟙_ (Ob L) ⟶ Y := Over.homMk z hz
    let φ : Y ⟶ Y ⊗ Y := lift (𝟙 Y) (toUnit Y ≫ y)
    have hφ : φ.left = pullback.lift (𝟙 Y.left) (Y.hom ≫ z) (by rw [Category.assoc, hz]; simp) := by
      apply pullback.hom_ext <;> simp [φ, y]
    have hcl : Stacks.SheafOfModules.pullbackPicardClass φ.left Λ hΛ = 0 := by
      rw [hlam φ]
      unfold Poincare.lam
      have e1 : φ ≫ (fst Y Y * snd Y Y) = translation Y y := by
        simp [φ, translation, MonObj.comp_mul]
      have e2 : φ ≫ fst Y Y = 𝟙 Y := by simp [φ]
      have e3 : φ ≫ snd Y Y = toUnit Y ≫ y := by simp [φ]
      rw [e1, e2, e3]
      show M.pbClass (translation Y y) - M.pbClass (𝟙 Y) - M.pbClass (toUnit Y ≫ y) = 0
      rw [h y, LineBundle.pbClass_id, LineBundle.pbClass_const M y]
      simp
    rw [← hφ]
    exact (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ.left Λ hΛ).1 hcl
  have hface : Nonempty ((Scheme.Modules.pullback
      (pullback.lift (Y.hom ≫ Stacks.Groupoids.unitPoint Y) (𝟙 Y.left)
        (by simp [Stacks.Groupoids.unitPoint_hom]))).obj Λ ≅ SheafOfModules.unit _) := by
    let ψ : Y ⟶ Y ⊗ Y := lift (toUnit Y ≫ η[Y]) (𝟙 Y)
    have hψ : ψ.left = pullback.lift (Y.hom ≫ Stacks.Groupoids.unitPoint Y) (𝟙 Y.left)
        (by simp [Stacks.Groupoids.unitPoint_hom]) := by
      apply pullback.hom_ext <;> simp [ψ]
    have hcl : Stacks.SheafOfModules.pullbackPicardClass ψ.left Λ hΛ = 0 := by
      rw [hlam ψ]
      unfold Poincare.lam
      have e1 : ψ ≫ (fst Y Y * snd Y Y) = 𝟙 Y := by
        simp [ψ, MonObj.comp_mul]
        rfl
      have e2 : ψ ≫ fst Y Y = toUnit Y ≫ η[Y] := by simp [ψ]
      have e3 : ψ ≫ snd Y Y = 𝟙 Y := by simp [ψ]
      rw [e1, e2, e3]
      show M.pbClass (𝟙 Y) - M.pbClass (toUnit Y ≫ η[Y]) - M.pbClass (𝟙 Y) = 0
      rw [LineBundle.pbClass_const M η[Y]]
      simp
    rw [← hψ]
    exact (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff ψ.left Λ hΛ).1 hcl
  obtain ⟨e⟩ := AlgebraicGeometry.Cube.nonempty_iso_unit_of_fibres_of_face Y.hom Y.hom Λ
    (Stacks.Groupoids.unitPoint Y) (Stacks.Groupoids.unitPoint_hom Y) hΛ hfib hface
  rw [← hlam φ, Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff]
  exact ⟨(RingedSpaceModuleAdjunction.modulePullback φ.left.toLRSHom.toShHom).mapIso e ≪≫
    RingedSpaceModuleAdjunction.modulePullbackObjUnitIso φ.left.toLRSHom.toShHom⟩

theorem LineBundle.pbClass_mul_of_translation_aux [IsAlgClosed L] (Y : Ob L) [GrpObj Y]
    [IsCommMonObj Y] [IsAbelianVariety L Y] (M : LineBundle Y)
    (h : ∀ y : 𝟙_ (Ob L) ⟶ Y, M.pbClass (translation Y y) = M.cls) :
    M.pbClass (μ[Y]) =
      M.pbClass (CartesianMonoidalCategory.fst Y Y) + M.pbClass (CartesianMonoidalCategory.snd Y Y) := by
  have h0 := LineBundle.lam_eq_zero_of_translation Y M h (𝟙 (Y ⊗ Y))
  unfold Poincare.lam at h0
  have h0' : Poincare.pc M.M M.inv (fst Y Y * snd Y Y) - Poincare.pc M.M M.inv (fst Y Y) -
      Poincare.pc M.M M.inv (snd Y Y) = 0 := by simpa using h0
  have : M.pbClass (fst Y Y * snd Y Y) - M.pbClass (fst Y Y) - M.pbClass (snd Y Y) = 0 := h0'
  have hm : (fst Y Y * snd Y Y) = μ[Y] := by
    show lift (fst Y Y) (snd Y Y) ≫ μ[Y] = μ[Y]
    simp
  rw [hm] at this
  rw [sub_sub, sub_eq_zero] at this
  exact this

end KLOS.AV

end
