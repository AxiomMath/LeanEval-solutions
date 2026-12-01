module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianCompat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4PicSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3z
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueCRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianColimSec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianDegExt

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The colimit step `relJacobianK_of_stage` (skeleton)

Stages are `k₁ : IntermediateField k K` with `k₁.FG`.  Leaves are numbered `L1 … L9`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Descent.Glue

universe u

namespace KLOS.Descent.Colim

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-! ### Bridges between `baseChangeStageMap` and the `bc`-language of B4 -/

/-- (L0, ~15 lines) a finitely generated intermediate field is essentially of finite type. -/
theorem essFT_of_fg {K : Type u} [Field K] [Algebra k K] (k₁ : IntermediateField k K) (hk : k₁.FG) :
    Algebra.EssFiniteType k k₁ :=
  IntermediateField.essFiniteType_iff.mpr hk

/-- The `k₁`-algebra structure on a larger stage. -/
abbrev stageAlg {K : Type u} [Field K] [Algebra k K] {k₁ k₃ : IntermediateField k K} (hk : k₁ ≤ k₃) :
    Algebra k₁ k₃ := (IntermediateField.inclusion hk).toRingHom.toAlgebra

/-- (L0') `k ⊆ k₁ ⊆ k₃` is a tower. -/
theorem stageTower {K : Type u} [Field K] [Algebra k K] {k₁ k₃ : IntermediateField k K}
    (hk : k₁ ≤ k₃) : letI := stageAlg hk; IsScalarTower k k₁ k₃ :=
  letI := stageAlg hk
  IsScalarTower.of_algebraMap_eq fun x => rfl

/-- (L0'') the tower `k₁ ⊆ k₃ ⊆ K`. -/
theorem stageTower' {K : Type u} [Field K] [Algebra k K] {k₁ k₃ : IntermediateField k K}
    (hk : k₁ ≤ k₃) : letI := stageAlg hk; IsScalarTower k₁ k₃ K :=
  letI := stageAlg hk
  IsScalarTower.of_algebraMap_eq fun x => rfl

/-! ### Bridges between `baseChangeStageMap` and the `bc`-language of B4 -/

/-- (L1, ~40 lines) `exists_stage_pic` for `X₀ = T`, `f₀ = π ≫ j ≫ P1.toSpec k` (`baseChangeK` is
definitionally `bc`, `bcTower = baseChangeStageMap`). -/
theorem stage_pic (K : Type u) [Field K] [Algebra k K] (h : Setting k U T j π)
    (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup) :
    ∃ (k₁ : IntermediateField k K) (_ : k₁.FG)
      (x₀ : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup),
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) x₀ = x := by
  haveI := h.compactSpace_T
  haveI := h.isOpenImmersion
  haveI := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated (π ≫ j ≫ P1.toSpec k) := by
    haveI : IsSeparated (P1.toSpec k) := inferInstance
    infer_instance
  haveI : QuasiSeparated (π ≫ j ≫ P1.toSpec k) := IsSeparated.instQuasiSeparated _
  haveI : QuasiSeparatedSpace T :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated (π ≫ j ≫ P1.toSpec k)
  exact exists_stage_pic T (π ≫ j ≫ P1.toSpec k) K x

/-- (L2, ~40 lines) `exists_stage_pic_zero`: a class at the stage `k₁` trivial in `K` is trivial at a
larger f.g. stage `k₃`. -/
theorem stage_pic_zero (K : Type u) [Field K] [Algebra k K] (h : Setting k U T j π)
    (k₁ : IntermediateField k K) (hk₁ : k₁.FG)
    (x₀ : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup)
    (hx : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) x₀ = 0) :
    ∃ (k₃ : IntermediateField k K) (hk : k₁ ≤ k₃) (_ : k₃.FG),
      letI := stageAlg hk
      haveI := stageTower hk
      haveI := stageTower' hk
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) (k₃ : Type u)) x₀ = 0 := by
  haveI := h.compactSpace_T
  haveI := h.isOpenImmersion
  haveI := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated (π ≫ j ≫ P1.toSpec k) := by
    haveI : IsSeparated (P1.toSpec k) := inferInstance
    infer_instance
  haveI : QuasiSeparated (π ≫ j ≫ P1.toSpec k) := IsSeparated.instQuasiSeparated _
  haveI : QuasiSeparatedSpace T :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated (π ≫ j ≫ P1.toSpec k)
  obtain ⟨k₃, hk, hk₃, h3⟩ := exists_stage_pic_zero T (π ≫ j ≫ P1.toSpec k) K k₁ hk₁ x₀ hx
  exact ⟨k₃, hk, hk₃, h3⟩

/-- (L3, ~15 lines) functoriality of the pullbacks along the tower `k₁ ⊆ k₃ ⊆ K`. -/
theorem pullback_tower (K : Type u) [Field K] [Algebra k K] {k₁ k₃ : IntermediateField k K}
    (hk : k₁ ≤ k₃) (x : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup) :
    letI := stageAlg hk
    haveI := stageTower hk
    haveI := stageTower' hk
    pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₃ : Type u) K)
      (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) (k₃ : Type u)) x) =
    pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) K) x := by
  letI := stageAlg hk
  haveI := stageTower hk
  haveI := stageTower' hk
  rw [← pullbackPicardHom_comp_apply, baseChangeStageMap_comp (j := j) (π := π) k₁ k₃ K]

section Sections

variable {f : k[X]} (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]

/-- (L4, ~150 lines, **separate worker**) **Sec equality descends**: `J` abelian (so lfp and
separated).  Two sections of `J(k₁ ⊗ A)` with the same image in `J(K ⊗ A)` agree in `J(k₃ ⊗ A)` for a
larger f.g. stage `k₃`.  Mathlib affine-transition-limit uniqueness for `Spec (K⊗A) = lim Spec (S⊗A)`
(`TraceSpreadCore.specConeIsLimit`) with the subalgebra→subfield conversion. -/
theorem exists_stage_sections_eq [IsAbelianScheme J] (K : Type u) [Field K] [Algebra k K]
    (k₁ : IntermediateField k K) (hk₁ : k₁.FG) (s t : Sec f J k₁)
    (h : SecMap f J (IntermediateField.val k₁) s = SecMap f J (IntermediateField.val k₁) t) :
    ∃ (k₃ : IntermediateField k K) (hk : k₁ ≤ k₃) (_ : k₃.FG),
      SecMap f J (IntermediateField.inclusion hk) s = SecMap f J (IntermediateField.inclusion hk) t := by
  haveI : LocallyOfFiniteType J.hom := inferInstance
  obtain ⟨M, hM, h'⟩ := ColimSec.exists_stage_pts_eq k (Localization.Away f) K J ⟨k₁, hk₁⟩ s t h
  exact ⟨M.1, hM, M.2, h'⟩

end Sections

/-! ### The colimit -/

section Colimit

variable (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c)
  (D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L → RelJacobianK h c R L)
  (K : Type u) [Field K] [Algebra k K]

/-- the stage datum at an f.g. intermediate field. -/
abbrev Dk (k₁ : IntermediateField k K) (hk : k₁.FG) : RelJacobianK h c R k₁ :=
  D k₁ (essFT_of_fg k₁ hk)

/-- (L5, ~25 lines) transition: `P0_{k₁}` pulls back into `P0_{k₃}` and `Φ` is natural (from `hD`). -/
theorem stage_P0_le
    (hD : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
           [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
           RelJacobianK.Compat h c R (D L hL) (D L' hL'))
    {k₁ k₃ : IntermediateField k K} (hk : k₁ ≤ k₃) (h₁ : k₁.FG) (h₃ : k₃.FG)
    (x : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup) (hx : x ∈ (Dk h c R D K k₁ h₁).P0) :
    letI := stageAlg hk
    haveI := stageTower hk
    pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) (k₃ : Type u)) x ∈
      (Dk h c R D K k₃ h₃).P0 := by
  letI := stageAlg hk
  haveI := stageTower hk
  exact (hD k₁ k₃ (essFT_of_fg k₁ h₁) (essFT_of_fg k₃ h₃)).P0_le x hx

theorem stage_Φ_nat
    (hD : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
           [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
           RelJacobianK.Compat h c R (D L hL) (D L' hL'))
    {k₁ k₃ : IntermediateField k K} (hk : k₁ ≤ k₃) (h₁ : k₁.FG) (h₃ : k₃.FG)
    (x : (Dk h c R D K k₁ h₁).P0) :
    letI := stageAlg hk
    haveI := stageTower hk
    (Dk h c R D K k₃ h₃).Φ (Multiplicative.ofAdd ⟨pullbackPicardHom
      (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) (k₃ : Type u)) (x : _),
        stage_P0_le h c R D K hD hk h₁ h₃ _ x.2⟩) =
    SecMap f R.J (IntermediateField.inclusion hk) ((Dk h c R D K k₁ h₁).Φ (Multiplicative.ofAdd x)) := by
  letI := stageAlg hk
  haveI := stageTower hk
  exact (hD k₁ k₃ (essFT_of_fg k₁ h₁) (essFT_of_fg k₃ h₃)).Φ_nat x

/-- `P0_K`: classes that come from `P0` at an f.g. stage. -/
def P0K
    (hD : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL')) :
    AddSubgroup (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup where
  carrier := {x | ∃ (k₁ : IntermediateField k K) (hk : k₁.FG)
    (x₀ : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup), x₀ ∈ (Dk h c R D K k₁ hk).P0 ∧
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) x₀ = x}
  add_mem' := by
    rintro _ _ ⟨k₁, h₁, x₀, hx₀, rfl⟩ ⟨k₂, h₂, y₀, hy₀, rfl⟩
    have h₃ : (k₁ ⊔ k₂).FG := IntermediateField.fg_sup h₁ h₂
    letI := stageAlg (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
    letI := stageAlg (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
    haveI := stageTower (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
    haveI := stageTower (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
    haveI := stageTower' (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
    haveI := stageTower' (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
    refine ⟨k₁ ⊔ k₂, h₃, _, add_mem
      (stage_P0_le h c R D K hD le_sup_left h₁ h₃ x₀ hx₀)
      (stage_P0_le h c R D K hD le_sup_right h₂ h₃ y₀ hy₀), ?_⟩
    rw [map_add, pullback_tower K le_sup_left, pullback_tower K le_sup_right]
  zero_mem' := ⟨⊥, IntermediateField.fg_bot, 0, zero_mem _, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨k₁, h₁, x₀, hx₀, rfl⟩
    exact ⟨k₁, h₁, -x₀, neg_mem hx₀, map_neg _ _⟩

/-- the stage-compatibility hypothesis, abbreviated. -/
abbrev StageCompat : Prop :=
  ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
    RelJacobianK.Compat h c R (D L hL) (D L' hL')

variable {h c R D K}

/-- `Φ_{k₁}(x₀)` pushed to `K`. -/
def phiAt (k₁ : IntermediateField k K) (hk : k₁.FG) (x₀ : (Dk h c R D K k₁ hk).P0) : Sec f R.J K :=
  SecMap f R.J (IntermediateField.val k₁) ((Dk h c R D K k₁ hk).Φ (Multiplicative.ofAdd x₀))

/-- (L7a, ~15 lines) functoriality of `SecMap`. -/
theorem SecMap_comp {L L' L'' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    [Field L''] [Algebra k L''] (ι : L →ₐ[k] L') (ι' : L' →ₐ[k] L'')
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] (s : Sec f J L) :
    SecMap f J ι' (SecMap f J ι s) = SecMap f J (ι'.comp ι) s := by
  simp only [SecMap, PtsAt.map_map]
  refine PtsAt.map_congr J ?_ _ _ s
  have := Algebra.TensorProduct.map_comp ι' ι (AlgHom.id k (Localization.Away f)) (AlgHom.id k _)
  rw [AlgHom.comp_id] at this
  exact RingHom.ext fun x => (AlgHom.congr_fun this x).symm

/-- (L7b, ~25 lines) `phiAt` is invariant under moving to a larger stage. -/
theorem phiAt_mono (hD : StageCompat h c R D) {k₁ k₃ : IntermediateField k K} (hk : k₁ ≤ k₃)
    (h₁ : k₁.FG) (h₃ : k₃.FG) (x₀ : (Dk h c R D K k₁ h₁).P0) :
    letI := stageAlg hk
    haveI := stageTower hk
    phiAt k₃ h₃ ⟨pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u)
      (k₃ : Type u)) (x₀ : _), stage_P0_le h c R D K hD hk h₁ h₃ _ x₀.2⟩ = phiAt k₁ h₁ x₀ := by
  letI := stageAlg hk
  haveI := stageTower hk
  unfold phiAt
  rw [stage_Φ_nat h c R D K hD hk h₁ h₃ x₀, SecMap_comp]
  rfl

/-- (L7c, ~50 lines) two stage representatives of the same class of `Pic(T_K)` have the same
`phiAt` (common stage `k₁ ⊔ k₂`, `stage_pic_zero`, `phiAt_mono`). -/
theorem phiAt_congr (hD : StageCompat h c R D) {k₁ k₂ : IntermediateField k K} (h₁ : k₁.FG)
    (h₂ : k₂.FG) (x₀ : (Dk h c R D K k₁ h₁).P0) (y₀ : (Dk h c R D K k₂ h₂).P0)
    (hxy : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) (x₀ : _) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₂ K) (y₀ : _)) :
    phiAt k₁ h₁ x₀ = phiAt k₂ h₂ y₀ := by
  have h₃ : (k₁ ⊔ k₂).FG := IntermediateField.fg_sup h₁ h₂
  letI := stageAlg (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  letI := stageAlg (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  haveI := stageTower (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  haveI := stageTower (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  haveI := stageTower' (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  haveI := stageTower' (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  set x₁ : (Dk h c R D K (k₁ ⊔ k₂) h₃).P0 := ⟨_, stage_P0_le h c R D K hD le_sup_left h₁ h₃ _ x₀.2⟩
  set y₁ : (Dk h c R D K (k₁ ⊔ k₂) h₃).P0 := ⟨_, stage_P0_le h c R D K hD le_sup_right h₂ h₃ _ y₀.2⟩
  have hK : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) ((k₁ ⊔ k₂ : IntermediateField k K) : Type u) K)
      ((x₁ : _) - (y₁ : _)) = 0 := by
    rw [map_sub, sub_eq_zero]
    show pullbackPicardHom _ (pullbackPicardHom _ _) = pullbackPicardHom _ (pullbackPicardHom _ _)
    rw [pullback_tower K le_sup_left, pullback_tower K le_sup_right]
    exact hxy
  obtain ⟨k₄, hk₄, h₄, h0⟩ := stage_pic_zero K h (k₁ ⊔ k₂) h₃ _ hK
  letI := stageAlg hk₄
  haveI := stageTower hk₄
  haveI := stageTower' hk₄
  rw [map_sub, sub_eq_zero] at h0
  have e1 := phiAt_mono hD (le_sup_left : k₁ ≤ k₁ ⊔ k₂) h₁ h₃ x₀
  have e2 := phiAt_mono hD (le_sup_right : k₂ ≤ k₁ ⊔ k₂) h₂ h₃ y₀
  have e3 := phiAt_mono hD hk₄ h₃ h₄ x₁
  have e4 := phiAt_mono hD hk₄ h₃ h₄ y₁
  rw [← e1, ← e2, ← e3, ← e4]
  congr 1
  exact Subtype.ext h0

/-- (L7d, ~40 lines) `phiAt` is additive at a fixed stage (it is a hom followed by `SecMap`). -/
theorem phiAt_add {k₁ : IntermediateField k K} (h₁ : k₁.FG) (x₀ y₀ : (Dk h c R D K k₁ h₁).P0) :
    phiAt k₁ h₁ (x₀ + y₀) = phiAt k₁ h₁ x₀ * phiAt k₁ h₁ y₀ := by
  unfold phiAt
  rw [← map_mul, ← map_mul]
  rfl

/-- (L7e, ~40 lines) `phiAt` is multiplicative on stage representatives. -/
theorem phiAt_mul (hD : StageCompat h c R D) {k₁ k₂ k₃ : IntermediateField k K} (h₁ : k₁.FG)
    (h₂ : k₂.FG) (h₃ : k₃.FG) (x₀ : (Dk h c R D K k₁ h₁).P0) (y₀ : (Dk h c R D K k₂ h₂).P0)
    (z₀ : (Dk h c R D K k₃ h₃).P0)
    (hz : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₃ K) (z₀ : _) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) (x₀ : _) +
        pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₂ K) (y₀ : _)) :
    phiAt k₃ h₃ z₀ = phiAt k₁ h₁ x₀ * phiAt k₂ h₂ y₀ := by
  have h' : (k₁ ⊔ k₂).FG := IntermediateField.fg_sup h₁ h₂
  letI := stageAlg (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  letI := stageAlg (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  haveI := stageTower (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  haveI := stageTower (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  haveI := stageTower' (le_sup_left : k₁ ≤ k₁ ⊔ k₂)
  haveI := stageTower' (le_sup_right : k₂ ≤ k₁ ⊔ k₂)
  set x₁ : (Dk h c R D K (k₁ ⊔ k₂) h').P0 := ⟨_, stage_P0_le h c R D K hD le_sup_left h₁ h' _ x₀.2⟩
  set y₁ : (Dk h c R D K (k₁ ⊔ k₂) h').P0 := ⟨_, stage_P0_le h c R D K hD le_sup_right h₂ h' _ y₀.2⟩
  have e1 := phiAt_mono hD (le_sup_left : k₁ ≤ k₁ ⊔ k₂) h₁ h' x₀
  have e2 := phiAt_mono hD (le_sup_right : k₂ ≤ k₁ ⊔ k₂) h₂ h' y₀
  have hw : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) ((k₁ ⊔ k₂ : IntermediateField k K) : Type u) K)
      ((x₁ + y₁ : (Dk h c R D K (k₁ ⊔ k₂) h').P0) : _) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₃ K) (z₀ : _) := by
    rw [hz, AddSubgroup.coe_add, map_add]
    exact congrArg₂ (· + ·) (pullback_tower K le_sup_left _) (pullback_tower K le_sup_right _)
  rw [← phiAt_congr hD h' h₃ (x₁ + y₁) z₀ hw, phiAt_add, e1, e2]

/-- a stage representative of a class of `Pic(T_K)`. -/
structure Rep (hD : StageCompat h c R D) (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup) where
  k₁ : IntermediateField k K
  hk : k₁.FG
  x₀ : (Dk h c R D K k₁ hk).P0
  eq : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) (x₀ : _) = x

theorem nonempty_rep (hD : StageCompat h c R D) (x : P0K h c R D K hD) :
    Nonempty (Rep (K := K) hD x.1) := by
  obtain ⟨k₁, hk, x₀, hx₀, hx⟩ := x.2
  exact ⟨⟨k₁, hk, ⟨x₀, hx₀⟩, hx⟩⟩

/-- `phiAt` of the chosen representative. -/
def phiRep (hD : StageCompat h c R D) (x : P0K h c R D K hD) : Sec f R.J K :=
  phiAt (nonempty_rep hD x).some.k₁ (nonempty_rep hD x).some.hk (nonempty_rep hD x).some.x₀

theorem phiRep_eq (hD : StageCompat h c R D) (x : P0K h c R D K hD) (r : Rep (K := K) hD x.1) :
    phiRep hD x = phiAt r.k₁ r.hk r.x₀ :=
  phiAt_congr hD _ _ _ _ ((nonempty_rep hD x).some.eq.trans r.eq.symm)

theorem phiAt_zero (hD : StageCompat h c R D) :
    phiAt (⊥ : IntermediateField k K) IntermediateField.fg_bot
      (0 : (Dk h c R D K ⊥ IntermediateField.fg_bot).P0) = 1 := by
  unfold phiAt
  have : (Multiplicative.ofAdd (0 : (Dk h c R D K ⊥ IntermediateField.fg_bot).P0)) = 1 := rfl
  rw [this, map_one, map_one]

theorem phiRep_zero (hD : StageCompat h c R D) : phiRep hD (0 : P0K h c R D K hD) = 1 :=
  (phiRep_eq hD 0 ⟨⊥, IntermediateField.fg_bot, 0, map_zero (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) ((⊥ : IntermediateField k K) : Type u) K))⟩).trans (phiAt_zero hD)

theorem phiRep_add (hD : StageCompat h c R D) (x y : P0K h c R D K hD) :
    phiRep hD (x + y) = phiRep hD x * phiRep hD y := by
  have rx := (nonempty_rep hD x).some
  have ry := (nonempty_rep hD y).some
  have rz := (nonempty_rep hD (x + y)).some
  have hz : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) rz.k₁ K) (rz.x₀ : _) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) rx.k₁ K) (rx.x₀ : _) +
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) ry.k₁ K) (ry.x₀ : _) := by
    exact rz.eq.trans ((AddSubgroup.coe_add _ x y).trans (congrArg₂ (· + ·) rx.eq.symm ry.eq.symm))
  rw [phiRep_eq hD _ rz, phiRep_eq hD x rx, phiRep_eq hD y ry]
  exact phiAt_mul hD rx.hk ry.hk rz.hk rx.x₀ ry.x₀ rz.x₀ hz

variable (h c R D K)

/-- `Φ_K` on `P0_K`: `phiAt` of a chosen stage representative. -/
def ΦK (hD : StageCompat h c R D) : Multiplicative (P0K h c R D K hD) →* Sec f R.J K where
  toFun x := phiRep hD x.toAdd
  map_one' := phiRep_zero hD
  map_mul' x y := phiRep_add hD x.toAdd y.toAdd

theorem ΦK_apply (hD : StageCompat h c R D) (x : P0K h c R D K hD) :
    ΦK h c R D K hD (Multiplicative.ofAdd x) = phiRep hD x := rfl

theorem ΦK_spec (hD : StageCompat h c R D)
    (k₁ : IntermediateField k K) (hk : k₁.FG) (x₀ : (Dk h c R D K k₁ hk).P0)
    (hx : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) (x₀ : _) ∈ P0K h c R D K hD) :
    ΦK h c R D K hD (Multiplicative.ofAdd ⟨_, hx⟩) = phiAt k₁ hk x₀ :=
  phiRep_eq hD ⟨_, hx⟩ ⟨k₁, hk, x₀, rfl⟩

/-- (L9a) the fibre `T_u` is compact and quasi-separated. -/
theorem fibre_qcqs (h : Setting k U T j π) (u : Spec (CommRingCat.of k) ⟶ U) :
    CompactSpace (fibre π u) ∧ QuasiSeparatedSpace (fibre π u) := by
  haveI := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated _
  haveI : QuasiCompact (pullback.snd π u) := inferInstance
  haveI : QuasiSeparated (pullback.snd π u) := inferInstance
  exact ⟨(quasiCompact_iff_compactSpace (pullback.snd π u)).1 inferInstance,
    (quasiSeparated_iff_quasiSeparatedSpace (pullback.snd π u)).1 inferInstance⟩

@[reassoc (attr := simp)] theorem fibreKι_fst (p : U ⟶ Spec (.of k)) (u : Spec (.of k) ⟶ U)
    (hu : u ≫ p = 𝟙 _) (K : Type u) [Field K] [Algebra k K] :
    fibreKι p π u hu K ≫ pullback.fst _ _ = pullback.fst _ _ ≫ fibreι π u := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem fibreKι_snd (p : U ⟶ Spec (.of k)) (u : Spec (.of k) ⟶ U)
    (hu : u ≫ p = 𝟙 _) (K : Type u) [Field K] [Algebra k K] :
    fibreKι p π u hu K ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

/-- (L9b) the fibre inclusions are compatible with the stage maps. -/
theorem fibreKι_tower (u : Spec (CommRingCat.of k) ⟶ U) (hu : u ≫ j ≫ P1.toSpec k = 𝟙 _)
    (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] :
    fibreKι (j ≫ P1.toSpec k) π u hu L' ≫ baseChangeStageMap (j := j) (π := π) L L' =
      bcTower (fibre π u) (fibreStructure π u) L L' ≫ fibreKι (j ≫ P1.toSpec k) π u hu L := by
  apply pullback.hom_ext
  · simp
    erw [Category.assoc, fibreKι_fst, bcTower_fst_assoc]
    rfl
  · simp
    exact ((Category.assoc _ _ _).trans ((congrArg
      (fun m => bcTower (fibre π u) (fibreStructure π u) L L' ≫ m)
      (fibreKι_snd (π := π) (j ≫ P1.toSpec k) u hu L)).trans
      (bcTower_snd (fibre π u) (fibreStructure π u) L L'))).symm

/-- (L9, ~60 lines, **separate worker**) the fibre `T_u` is qcqs; `exists_stage_pic_zero` applied to
`X₀ = T_u`, `f₀ = fibreStructure π u`, with the compatibility
`fibreKι k₃ ≫ baseChangeStageMap k₁ k₃ = (bcMap-type map on fibres) ≫ fibreKι k₁`: if a class
at the stage `k₁` is trivial on the fibre `T_{u,K}`, it is trivial on `T_{u,k₃}` for some
f.g. `k₃ ≥ k₁`. -/
theorem stage_fibre_zero (h : Setting k U T j π) (a : k) (ha : f.eval a ≠ 0)
    (k₁ : IntermediateField k K) (hk₁ : k₁.FG)
    (x₀ : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup)
    (hx : pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 K)
      (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) x₀) = 0) :
    ∃ (k₃ : IntermediateField k K) (hk : k₁ ≤ k₃) (_ : k₃.FG),
      letI := stageAlg hk
      haveI := stageTower hk
      pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 (k₃ : Type u))
        (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) (k₃ : Type u))
          x₀) = 0 := by
  obtain ⟨hc, hqs⟩ := fibre_qcqs h (c.pt a ha).1
  haveI := hc
  haveI := hqs
  set y := pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2
    (k₁ : Type u)) x₀ with hy
  have hy0 : pullbackPicardHom (bcTower (fibre π (c.pt a ha).1) (fibreStructure π (c.pt a ha).1)
      (k₁ : Type u) K) y = 0 := by
    exact ((pullbackPicardHom_comp_apply _ _ x₀).symm.trans
      ((congrArg (fun m => pullbackPicardHom m x₀)
        (fibreKι_tower (j := j) (π := π) (c.pt a ha).1 (c.pt a ha).2 (k₁ : Type u) K).symm).trans
      (pullbackPicardHom_comp_apply _ _ x₀))).trans hx
  obtain ⟨k₃, hk, h₃, h0⟩ := exists_stage_pic_zero (fibre π (c.pt a ha).1)
    (fibreStructure π (c.pt a ha).1) K k₁ hk₁ y hy0
  refine ⟨k₃, hk, h₃, ?_⟩
  letI := stageAlg hk
  haveI := stageTower hk
  exact ((pullbackPicardHom_comp_apply _ _ x₀).symm.trans
    ((congrArg (fun m => pullbackPicardHom m x₀)
      (fibreKι_tower (j := j) (π := π) (c.pt a ha).1 (c.pt a ha).2 (k₁ : Type u) (k₃ : Type u))).trans
    (pullbackPicardHom_comp_apply _ _ x₀))).trans h0

/-- Assembled datum. -/
def DK (hD : StageCompat h c R D) : RelJacobianK h c R K where
  P0 := P0K h c R D K hD
  mem_of_trivial := by
    intro a ha x hx
    obtain ⟨k₁, h₁, x₀, rfl⟩ := stage_pic K h x
    obtain ⟨k₃, hk, h₃, h0⟩ := stage_fibre_zero (c := c) K h a ha k₁ h₁ x₀ hx
    letI := stageAlg hk
    haveI := stageTower hk
    haveI := stageTower' hk
    refine ⟨k₃, h₃, _, (Dk h c R D K k₃ h₃).mem_of_trivial a ha _ h0, ?_⟩
    exact pullback_tower K hk x₀
  Φ := ΦK h c R D K hD
  vanishes := by
    intro a ha x hx
    have r := (nonempty_rep hD x).some
    have hx' : pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 K)
        (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) r.k₁ K) (r.x₀ : _)) = 0 := by
      rw [r.eq]; exact hx
    obtain ⟨k₃, hk, h₃, h0⟩ := stage_fibre_zero (c := c) K h a ha r.k₁ r.hk r.x₀ hx'
    letI := stageAlg hk
    haveI := stageTower hk
    haveI := stageTower' hk
    have hv := (Dk h c R D K k₃ h₃).vanishes a ha
      ⟨_, stage_P0_le h c R D K hD hk r.hk h₃ _ r.x₀.2⟩ h0
    have e : ΦK h c R D K hD (Multiplicative.ofAdd x) = phiAt k₃ h₃
        ⟨_, stage_P0_le h c R D K hD hk r.hk h₃ _ r.x₀.2⟩ :=
      ((ΦK_apply h c R D K hD x).trans (phiRep_eq hD x r)).trans (phiAt_mono hD hk r.hk h₃ r.x₀).symm
    rw [e]
    unfold phiAt
    exact (Sp_SecMap f R.J (IntermediateField.val k₃) (algebraMap k k₃ a)
      (isUnit_aeval_algebraMap f a ha) _ _).trans (by rw [hv]; exact map_one _)
  ker_torsion := by
    intro x hx
    have r := (nonempty_rep hD x).some
    have e : phiAt r.k₁ r.hk r.x₀ = 1 := (phiRep_eq hD x r).symm.trans ((ΦK_apply h c R D K hD x).symm.trans hx)
    have hS : SecMap f R.J (IntermediateField.val r.k₁) ((Dk h c R D K r.k₁ r.hk).Φ
        (Multiplicative.ofAdd r.x₀)) = SecMap f R.J (IntermediateField.val r.k₁) 1 := by
      exact e.trans (map_one _).symm
    obtain ⟨k₃, hk, h₃, hS3⟩ := exists_stage_sections_eq R.J K r.k₁ r.hk _ _ hS
    letI := stageAlg hk
    haveI := stageTower hk
    haveI := stageTower' hk
    have h1 : (Dk h c R D K k₃ h₃).Φ (Multiplicative.ofAdd
        ⟨_, stage_P0_le h c R D K hD hk r.hk h₃ _ r.x₀.2⟩) = 1 := by
      refine (stage_Φ_nat h c R D K hD hk r.hk h₃ r.x₀).trans ?_
      exact hS3.trans (map_one _)
    have ht := (Dk h c R D K k₃ h₃).ker_torsion _ h1
    have := ((pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₃ : Type u) K)).comp
      (AddSubgroup.subtype _)).isOfFinAddOrder ht
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at this
    rw [pullback_tower K hk, r.eq] at this
    obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp this
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext (by simpa using hn0)⟩

/-- Classes whose image over `K ⊗ A` has degree `0` on all fibres lie in `P0_K`. -/
theorem DK_degZero_mem
    (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J)
    (hCanon : ∀ (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)],
        haveI := isDomain_away hf; Glue.CanonFor (M hf) L (D L hL))
    (hD : StageCompat h c R D) (hf : f ≠ 0)
    (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup)
    (hx : pullbackPicardHom (Stage.toTL (π := π) c K) x ∈ famDegZero c π (inclA f K)) :
    x ∈ (DK h c R D K hD).P0 := by
  haveI := isDomain_away hf
  obtain ⟨k₁, hk, x₀, rfl⟩ := stage_pic K h x
  haveI := isDomain_tensor (f := f) (k₁ : Type u) hf
  have h0 := DegExt.stage_degZero h c hf (k₁ : Type u) K x₀ hx
  have h1 := (hCanon hf k₁ (essFT_of_fg k₁ hk)).degZero_mem x₀ h0
  exact ⟨k₁, hk, x₀, h1, rfl⟩

/-- (L10, ~60 lines) `PhiCompat` and `CanonFor` for `D₁ = Dk`: from `ΦK_spec` and `hCanon`. -/
theorem relJacobianK_of_stage_aux
    (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J)
    (hCanon : ∀ (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)],
        haveI := isDomain_away hf; Glue.CanonFor (M hf) L (D L hL))
    (hD : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL')) :
    ∃ D' : RelJacobianK h c R K, (∀ (hf : f ≠ 0) (k₁ : IntermediateField k K), k₁.FG →
      ∀ [IsDomain (k₁ ⊗[k] Localization.Away f)], ∃ D₁ : RelJacobianK h c R k₁,
        Glue.PhiCompat R K D' k₁ D₁ ∧ (haveI := isDomain_away hf; Glue.CanonFor (M hf) k₁ D₁)) ∧
      (∀ (_ : f ≠ 0) (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup),
        pullbackPicardHom (Stage.toTL (π := π) c K) x ∈ famDegZero c π (inclA f K) → x ∈ D'.P0) := by
  refine ⟨DK h c R D K hD, fun hf k₁ hk _ => ⟨Dk h c R D K k₁ hk, ?_, hCanon hf k₁ (essFT_of_fg k₁ hk)⟩,
    fun hf x hx => DK_degZero_mem h c R D K M hCanon hD hf x hx⟩
  intro x
  have hx : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) k₁ K) (x : _) ∈
      P0K h c R D K hD := ⟨k₁, hk, x, x.2, rfl⟩
  exact ⟨hx, ΦK_spec h c R D K hD k₁ hk x hx⟩


end Colimit

end KLOS.Descent.Colim

end
