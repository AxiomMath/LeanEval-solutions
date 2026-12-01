module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL4Aux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.AbelianSchemeTensor

set_option maxSynthPendingDepth 3

/-!
# (L3a) additivity of the classifying maps: the generic-to-everywhere core for one `N`

`core_gen`: for a regular domain `D` of finite type over `A'` (with `A' → D` injective), an abelian
scheme `𝒥` and **any** `N ∈ Pic(T_D ×_D 𝒥_D)`, if `N` pulled back along `ω_{γ,b}` is trivial for
all generic `(γ, b)`, it is trivial for all `(γ, b)`.  (This is the proof of `L4Aux.core` with the
difference `Ndiff` replaced by an arbitrary class.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading KLOS.Neron.Spec

universe u

namespace KLOS.Neron.Spec.R2.L3aHom

open KLOS.Neron.Spec.R2.L4Aux

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} (c' : Chart (j ≫ P1.toSpec k) f')
  (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]

theorem core_gen [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] (h : Setting k U T j π)
    {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] [IsDomain D] [IsRegularRing D]
    [Algebra.FiniteType (Localization.Away f') D]
    (hinj : Function.Injective (algebraMap (Localization.Away f') D))
    (N : (prodScheme c' π 𝒥 D).picardGroup)
    (hgen : ∀ {L : Type u} [Field L] (γ : D →+* L) (ψ : Localization.Away f' →+* L)
        (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ),
        Function.Injective ψ → EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ b) N = 0)
    {L : Type u} [Field L] (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ b) N = 0 := by
  have hp := regularFibration_prod c' 𝒥 h (D := D) hinj
  haveI := hp.isIntegral
  set X := (restrictGrpObj D 𝒥).left with hX
  obtain ⟨γ₀, b₀, hb₀⟩ := exists_pt 𝒥 (D := D) (X.fromSpecResidueField (genericPoint X))
  obtain ⟨hinj₀, hess₀⟩ := generic_point_good 𝒥 h hinj γ₀ b₀ hb₀
  have z₀ := hgen γ₀ _ rfl hinj₀ hess₀ b₀
  have z₁ := (omega_zero_iff c' 𝒥 γ₀ _ rfl b₀ N).1 z₀
  rw [hb₀] at z₁
  have z₂ := pic_trivial_on_fibres_general hp (X.fromSpecResidueField (genericPoint X))
    ⟨Iso.refl _, (Category.id_comp _).symm⟩ N z₁ (ptX 𝒥 γ ψ hψ b)
  exact (omega_zero_iff c' 𝒥 γ ψ hψ b N).2 z₂

section Maps

variable {𝒥' : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥']
  {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] {L : Type u} [Field L]

/-- `𝒥'_D ⟶ 𝒥_D` induced by `φ : 𝒥' ⟶ 𝒥`. -/
def jacHom (φ : 𝒥' ⟶ 𝒥) (D : Type u) [CommRing D] [Algebra (Localization.Away f') D] :
    (restrictGrpObj D 𝒥').left ⟶ (restrictGrpObj D 𝒥).left :=
  pullback.map 𝒥'.hom (specAlg _ D) 𝒥.hom (specAlg _ D) φ.left (𝟙 _) (𝟙 _)
    (by simpa using Over.w φ) (by simp)

theorem jacHom_fst (φ : 𝒥' ⟶ 𝒥) :
    jacHom 𝒥 φ D ≫ pullback.fst 𝒥.hom (specAlg _ D) =
      pullback.fst 𝒥'.hom (specAlg _ D) ≫ φ.left :=
  pullback.lift_fst _ _ _

theorem jacHom_snd (φ : 𝒥' ⟶ 𝒥) :
    jacHom 𝒥 φ D ≫ pullback.snd 𝒥.hom (specAlg _ D) =
      pullback.snd 𝒥'.hom (specAlg _ D) := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- `Y_D' ⟶ Y_D` induced by `φ : 𝒥' ⟶ 𝒥`. -/
def prodHom (φ : 𝒥' ⟶ 𝒥) (D : Type u) [CommRing D] [Algebra (Localization.Away f') D] :
    prodScheme c' π 𝒥' D ⟶ prodScheme c' π 𝒥 D :=
  pullback.map _ _ _ _ (𝟙 _) (jacHom 𝒥 φ D) (𝟙 _) (by simp)
    (by rw [Category.comp_id]; exact (jacHom_snd 𝒥 φ).symm)

theorem omega_prodHom (φ : 𝒥' ⟶ 𝒥) (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥' ψ) :
    omega (π := π) c' 𝒥' γ ψ hψ b ≫ prodHom c' 𝒥 φ D =
      omega (π := π) c' 𝒥 γ ψ hψ (b ≫ φ) := by
  have key : ((restrictPts' 𝒥' γ ψ hψ).symm b).left ≫ jacHom 𝒥 φ D =
      ((restrictPts' 𝒥 γ ψ hψ).symm (b ≫ φ)).left := by
    refine pullback.hom_ext (f := 𝒥.hom) (g := specAlg _ D) ?_ ?_
    · erw [Category.assoc, jacHom_fst, ← Category.assoc, restrictPts'_symm_fst 𝒥' γ ψ hψ b,
        restrictPts'_symm_fst 𝒥 γ ψ hψ (b ≫ φ)]
      rfl
    · erw [Category.assoc, jacHom_snd, restrictPts'_symm_snd 𝒥' γ ψ hψ b,
        restrictPts'_symm_snd 𝒥 γ ψ hψ (b ≫ φ)]
  apply pullback.hom_ext
  · rw [Category.assoc]
    have h1 : prodHom c' 𝒥 φ D ≫ pullback.fst (relπ c' π (algebraMap _ D)) (restrictGrpObj D 𝒥).hom = pullback.fst (relπ c' π (algebraMap _ D)) (restrictGrpObj D 𝒥').hom := by
      unfold prodHom; rw [pullback.lift_fst, Category.comp_id]
    rw [h1, omega_fst, omega_fst]
  · rw [Category.assoc]
    have h1 : prodHom c' 𝒥 φ D ≫ pullback.snd (relπ c' π (algebraMap _ D)) (restrictGrpObj D 𝒥).hom = pullback.snd (relπ c' π (algebraMap _ D)) (restrictGrpObj D 𝒥').hom ≫ jacHom 𝒥 φ D := by
      unfold prodHom; rw [pullback.lift_snd]
    rw [h1, ← Category.assoc, omega_snd, omega_snd, Category.assoc, key]

theorem omega_eq_clsMap (γ : D →+* L) (b : PtsAt 𝒥 (γ.comp (algebraMap (Localization.Away f') D))) :
    omega (π := π) c' 𝒥 γ _ rfl b = clsMap c' π 𝒥 γ b := rfl

end Maps
theorem pb_omega {𝒥' : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥']
    {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] {L : Type u} [Field L]
    (φ : 𝒥' ⟶ 𝒥) (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥' ψ)
    (x : (prodScheme c' π 𝒥 D).picardGroup) :
    pullbackPicardHom (omega (π := π) c' 𝒥' γ ψ hψ b) (pullbackPicardHom (prodHom c' 𝒥 φ D) x) =
      pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ (b ≫ φ)) x :=
  (pullbackPicardHom_comp_apply _ _ x).symm.trans (by rw [omega_prodHom])

theorem pb_omega' {𝒥' : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥']
    {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] {L : Type u} [Field L]
    (φ : 𝒥' ⟶ 𝒥) (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥' ψ) (b₀ : PtsAt 𝒥 ψ)
    (hb : b ≫ φ = b₀) (x : (prodScheme c' π 𝒥 D).picardGroup) :
    pullbackPicardHom (omega (π := π) c' 𝒥' γ ψ hψ b) (pullbackPicardHom (prodHom c' 𝒥 φ D) x) =
      pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ b₀) x := by
  subst hb
  exact pb_omega c' 𝒥 φ γ ψ hψ b x

open MonoidalCategory CartesianMonoidalCategory in
theorem poincare_hom_main [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] (h : Setting k U T j π)
    (P : PoincareData c' π 𝒥) {L : Type u} [Field L] (β : P.cov.B →+* L)
    (b b' : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) :
    cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b' := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  haveI := P.cov.isDomain
  haveI : IsRegularRing P.cov.B := KLOS.Neron.Spec.R2.L6.cover_isRegularRing P.cov
  haveI : Algebra.FiniteType (Localization.Away f') P.cov.B :=
    Algebra.FiniteType.trans (S := Localization.Away P.cov.a) inferInstance inferInstance
  haveI : IsAbelianScheme (tensorObj 𝒥 𝒥) := KLOS.Neron.isAbelianScheme_tensor 𝒥
  let N : (prodScheme c' π (tensorObj 𝒥 𝒥) P.cov.B).picardGroup :=
    pullbackPicardHom (prodHom c' 𝒥 (MonObj.mul : tensorObj 𝒥 𝒥 ⟶ 𝒥) P.cov.B) P.PB
      - pullbackPicardHom (prodHom c' 𝒥 (fst 𝒥 𝒥) P.cov.B) P.PB
      - pullbackPicardHom (prodHom c' 𝒥 (snd 𝒥 𝒥) P.cov.B) P.PB
  have key : ∀ {L : Type u} [Field L] (γ : P.cov.B →+* L)
      (b₁ b₂ : PtsAt 𝒥 (γ.comp (algebraMap (Localization.Away f') P.cov.B))),
      pullbackPicardHom (omega (π := π) c' (tensorObj 𝒥 𝒥) γ _ rfl (lift b₁ b₂)) N =
        cls c' π 𝒥 P.PB γ (b₁ * b₂) - cls c' π 𝒥 P.PB γ b₁ - cls c' π 𝒥 P.PB γ b₂ := by
    intro L _ γ b₁ b₂
    simp only [N]
    rw [map_sub, map_sub]
    have e1 := pb_omega' (π := π) c' 𝒥 (MonObj.mul : tensorObj 𝒥 𝒥 ⟶ 𝒥) γ _ rfl (lift b₁ b₂)
      (b₁ * b₂) (Hom.mul_def _ _).symm P.PB
    have e2 := pb_omega' (π := π) c' 𝒥 (fst 𝒥 𝒥) γ _ rfl (lift b₁ b₂) b₁ (lift_fst _ _) P.PB
    have e3 := pb_omega' (π := π) c' 𝒥 (snd 𝒥 𝒥) γ _ rfl (lift b₁ b₂) b₂ (lift_snd _ _) P.PB
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) e1 e2) e3
  have hgen : ∀ {L : Type u} [Field L] (γ : P.cov.B →+* L)
      (ψ : Localization.Away f' →+* L)
      (hψ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
      Function.Injective ψ → EssFT ψ → ∀ b : PtsAt (tensorObj 𝒥 𝒥) ψ,
        pullbackPicardHom (omega (π := π) c' (tensorObj 𝒥 𝒥) γ ψ hψ b) N = 0 := by
    intro L _ γ ψ hψ hi he b
    subst hψ
    have hb : b = lift (b ≫ fst 𝒥 𝒥) (b ≫ snd 𝒥 𝒥) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hb, key, sub_sub, sub_eq_zero, ← (P.generic γ hi he).2.1]
  have := core_gen c' (tensorObj 𝒥 𝒥) h P.cov.algebraMap_injective N hgen β _ rfl (lift b b')
  rw [key, sub_sub, sub_eq_zero] at this
  exact this

end KLOS.Neron.Spec.R2.L3aHom

end

