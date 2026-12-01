module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL4AuxAlg
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FunctionFieldEssFiniteType

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `RelPicL4.cls_eq_of_generic_pair`

**Route.**
1. (`exists_domain_factor`) `R` étale over a Dedekind ring, hence regular and reduced; a field point
   `γ : R → L` factors through `D = R/𝔭` for a minimal prime `𝔭`: `D` is a regular domain of finite
   type over `A' = k[X]_{f'}` with `A' → D` injective.
2. (`prodMap`, `Ndiff`) for `β : B → D` over `A'` there is a base change map
   `prodScheme D ⟶ prodScheme B`; `N = (β₁)^*PB - (β₂)^*PB` on `Y = T_D ×_D 𝒥_D`.
3. (`cls_sub_eq`) `cls_{γβ₁}(b) - cls_{γβ₂}(b)` is the pullback of `N` along `ω : T_ψ ⟶ Y`.
4. (`regularFibration_prod`) `Y → X = 𝒥_D` is a `RegularFibration` (`X` smooth over the regular
   scheme `Spec D`, hence regular; fibres of `Y → X` are fibres of `T → U`, geometrically integral).
5. (`generic_trivial`) `N` is trivial on the fibre over the generic point of `X` (hypothesis `hgen`
   at `L = κ(ζ)` with the tautological point).
6. `pic_trivial_on_fibres_general` then gives triviality at every field point of `X`, i.e. the
   conclusion at an arbitrary `b`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading KLOS.Neron.Spec

universe u

namespace KLOS.Neron.Spec.R2.L4Aux

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} (c' : Chart (j ≫ P1.toSpec k) f')
  (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]

section Maps

variable {B D : Type u} [CommRing B] [CommRing D] [Algebra (Localization.Away f') B]
  [Algebra (Localization.Away f') D]

/-- `𝒥_D ⟶ 𝒥_B` for an `A'`-algebra map `β : B → D`. -/
def jacMap (β : B →ₐ[Localization.Away f'] D) :
    (restrictGrpObj D 𝒥).left ⟶ (restrictGrpObj B 𝒥).left :=
  pullback.map 𝒥.hom (specAlg _ D) 𝒥.hom (specAlg _ B) (𝟙 _)
    (Spec.map (CommRingCat.ofHom β.toRingHom)) (𝟙 _) (by simp)
    (by
      rw [specAlg, specAlg, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (β.commutes x).symm)))

/-- `T_D ⟶ T_B` for an `A'`-algebra map `β : B → D`. -/
def relMap (β : B →ₐ[Localization.Away f'] D) :
    relFibre c' π (algebraMap (Localization.Away f') D) ⟶
      relFibre c' π (algebraMap (Localization.Away f') B) :=
  pullback.map π (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D)) ≫ c'.ι) π
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') B)) ≫ c'.ι) (𝟙 _)
    (Spec.map (CommRingCat.ofHom β.toRingHom)) (𝟙 _) (by simp)
    (by
      rw [Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      exact congrArg (· ≫ c'.ι) (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun x => (β.commutes x).symm))))

theorem relMap_snd (β : B →ₐ[Localization.Away f'] D) :
    relMap c' (π := π) β ≫ relπ c' π (algebraMap (Localization.Away f') B) =
      relπ c' π (algebraMap (Localization.Away f') D) ≫
        Spec.map (CommRingCat.ofHom β.toRingHom) := by
  simp [relMap, relπ]

theorem jacMap_snd (β : B →ₐ[Localization.Away f'] D) :
    jacMap 𝒥 β ≫ (restrictGrpObj B 𝒥).hom =
      (restrictGrpObj D 𝒥).hom ≫ Spec.map (CommRingCat.ofHom β.toRingHom) := by
  change jacMap 𝒥 β ≫ pullback.snd 𝒥.hom (specAlg _ B) =
    pullback.snd 𝒥.hom (specAlg _ D) ≫ _
  exact pullback.lift_snd _ _ _

/-- `Y_D = T_D ×_D 𝒥_D ⟶ Y_B = T_B ×_B 𝒥_B`. -/
def prodMap (β : B →ₐ[Localization.Away f'] D) :
    prodScheme c' π 𝒥 D ⟶ prodScheme c' π 𝒥 B :=
  pullback.map _ _ _ _ (relMap c' (π := π) β) (jacMap 𝒥 β)
    (Spec.map (CommRingCat.ofHom β.toRingHom)) (relMap_snd c' β).symm (jacMap_snd 𝒥 β).symm

end Maps

section Omega

variable {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] {L : Type u} [Field L]

theorem restrictPts'_left {R₁ R₂ T' : Type u} [CommRing R₁] [CommRing R₂] [CommRing T']
    [Algebra R₁ R₂] (𝒢 : Over (Spec (CommRingCat.of R₁))) [GrpObj 𝒢]
    (ψ : R₂ →+* T') (ψ₁ : R₁ →+* T') (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁)
    (w : PtsAt (restrictGrpObj R₂ 𝒢) ψ) :
    (restrictPts' 𝒢 ψ ψ₁ hψ w).left = w.left ≫ pullback.fst 𝒢.hom (specAlg R₁ R₂) := by
  subst hψ
  exact restrictPts_left 𝒢 w

/-- The map `T_ψ ⟶ T_D` attached to `γ : D → L`, `ψ = γ ∘ (A' → D)`. -/
def omegaAux (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) :
    baseFibre c' π ψ ⟶ relFibre c' π (algebraMap (Localization.Away f') D) :=
  pullback.lift (baseFibreι c' π ψ) (baseFibreπ c' π ψ ≫ Spec.map (CommRingCat.ofHom γ))
    (by
      have hc : baseFibreι c' π ψ ≫ π = baseFibreπ c' π ψ ≫
          (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι) := pullback.condition
      subst hψ
      rw [hc]; simp only [Category.assoc]; rw [← Spec.map_comp_assoc]; rfl)

/-- The map `T_ψ ⟶ T_D ×_D 𝒥_D` attached to `γ : D → L`, `ψ = γ ∘ (A' → D)` and `b ∈ 𝒥(ψ)`. -/
def omega (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    baseFibre c' π ψ ⟶ prodScheme c' π 𝒥 D :=
  pullback.lift (omegaAux c' γ ψ hψ)
    (baseFibreπ c' π ψ ≫ ((restrictPts' 𝒥 γ ψ hψ).symm b).left)
    (by
      have hb := Over.w ((restrictPts' 𝒥 γ ψ hψ).symm b)
      simp only [Over.mk_hom] at hb
      rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _)

theorem restrictPts'_symm_fst {R₁ R₂ T' : Type u} [CommRing R₁] [CommRing R₂] [CommRing T']
    [Algebra R₁ R₂] (𝒢 : Over (Spec (CommRingCat.of R₁))) [GrpObj 𝒢]
    (ψ : R₂ →+* T') (ψ₁ : R₁ →+* T') (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁)
    (b : PtsAt 𝒢 ψ₁) :
    ((restrictPts' 𝒢 ψ ψ₁ hψ).symm b).left ≫ pullback.fst 𝒢.hom (specAlg R₁ R₂) = b.left := by
  have := restrictPts'_left 𝒢 ψ ψ₁ hψ ((restrictPts' 𝒢 ψ ψ₁ hψ).symm b)
  rw [MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem restrictPts'_symm_snd {R₁ R₂ T' : Type u} [CommRing R₁] [CommRing R₂] [CommRing T']
    [Algebra R₁ R₂] (𝒢 : Over (Spec (CommRingCat.of R₁))) [GrpObj 𝒢]
    (ψ : R₂ →+* T') (ψ₁ : R₁ →+* T') (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁)
    (b : PtsAt 𝒢 ψ₁) :
    ((restrictPts' 𝒢 ψ ψ₁ hψ).symm b).left ≫ pullback.snd 𝒢.hom (specAlg R₁ R₂) =
      Spec.map (CommRingCat.ofHom ψ) :=
  Over.w ((restrictPts' 𝒢 ψ ψ₁ hψ).symm b)

end Omega

section ClsFor

variable {B D : Type u} [CommRing B] [CommRing D] [Algebra (Localization.Away f') B]
  [Algebra (Localization.Away f') D] {L : Type u} [Field L]

theorem prodMap_fst (β : B →ₐ[Localization.Away f'] D) :
    prodMap c' 𝒥 β ≫ pullback.fst (relπ c' π (algebraMap (Localization.Away f') B))
        (restrictGrpObj B 𝒥).hom =
      pullback.fst _ _ ≫ relMap c' (π := π) β :=
  pullback.lift_fst _ _ _

theorem prodMap_snd (β : B →ₐ[Localization.Away f'] D) :
    prodMap c' 𝒥 β ≫ pullback.snd (relπ c' π (algebraMap (Localization.Away f') B))
        (restrictGrpObj B 𝒥).hom =
      pullback.snd _ _ ≫ jacMap 𝒥 β :=
  pullback.lift_snd _ _ _

theorem omega_fst (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    omega c' 𝒥 γ ψ hψ b ≫ pullback.fst (relπ c' π (algebraMap (Localization.Away f') D))
        (restrictGrpObj D 𝒥).hom = omegaAux c' γ ψ hψ :=
  pullback.lift_fst _ _ _

theorem omega_snd (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    omega c' 𝒥 γ ψ hψ b ≫ pullback.snd (relπ c' π (algebraMap (Localization.Away f') D))
        (restrictGrpObj D 𝒥).hom =
      baseFibreπ c' π ψ ≫ ((restrictPts' 𝒥 γ ψ hψ).symm b).left :=
  pullback.lift_snd _ _ _

theorem clsFor_eq (PB : (prodScheme c' π 𝒥 B).picardGroup) (β : B →ₐ[Localization.Away f'] D)
    (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ)
    (hψ' : (γ.comp β.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB (γ.comp β.toRingHom) ψ hψ' b =
      pullbackPicardHom (omega c' 𝒥 γ ψ hψ b) (pullbackPicardHom (prodMap c' 𝒥 β) PB) := by
  subst hψ'
  have key : clsMap c' π 𝒥 (γ.comp β.toRingHom) b = omega c' 𝒥 γ _ hψ b ≫ prodMap c' 𝒥 β := by
    have e1 : clsAux c' π (γ.comp β.toRingHom) = omegaAux c' γ _ hψ ≫ relMap c' (π := π) β := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        simp only [clsAux, omegaAux, relMap, pullback.lift_fst, pullback.map, Category.comp_id,
          pullback.lift_fst_assoc]
      · rw [Category.assoc]
        simp only [clsAux, omegaAux, relMap, pullback.lift_snd, pullback.map,
          pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
        rfl
    have e2 : ((restrictPts 𝒥 (γ.comp β.toRingHom)).symm b).left =
        ((restrictPts' 𝒥 γ _ hψ).symm b).left ≫ jacMap 𝒥 β := by
      refine pullback.hom_ext (f := 𝒥.hom) (g := specAlg _ B) ?_ ?_
      · have h1 := restrictPts'_symm_fst 𝒥 (γ.comp β.toRingHom) _ rfl b
        have h2 := restrictPts'_symm_fst 𝒥 γ _ hψ b
        have jf : jacMap 𝒥 β ≫ pullback.fst 𝒥.hom (specAlg _ B) =
            pullback.fst 𝒥.hom (specAlg _ D) := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        refine h1.trans (h2.symm.trans ?_)
        erw [Category.assoc, jf]
      · have h1 := restrictPts'_symm_snd 𝒥 (γ.comp β.toRingHom) _ rfl b
        have h2 := restrictPts'_symm_snd 𝒥 γ _ hψ b
        have jf : jacMap 𝒥 β ≫ pullback.snd 𝒥.hom (specAlg _ B) =
            pullback.snd 𝒥.hom (specAlg _ D) ≫ Spec.map (CommRingCat.ofHom β.toRingHom) :=
          pullback.lift_snd _ _ _
        refine h1.trans ?_
        erw [Category.assoc, jf, ← Category.assoc, h2, ← Spec.map_comp]
        rfl
    apply pullback.hom_ext
    · rw [Category.assoc, prodMap_fst, ← Category.assoc, omega_fst, ← e1]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, prodMap_snd, ← Category.assoc, omega_snd, Category.assoc, ← e2]
      exact pullback.lift_snd _ _ _
  change pullbackPicardHom (clsMap c' π 𝒥 (γ.comp β.toRingHom) b) PB = _
  rw [key, ← pullbackPicardHom_comp_apply]

end ClsFor

section Fibre

variable {D : Type u} [CommRing D] [Algebra (Localization.Away f') D] {L : Type u} [Field L]

/-- The projection `Y_D = T_D ×_D 𝒥_D ⟶ 𝒥_D`. -/
abbrev projY (π : T ⟶ U) (D : Type u) [CommRing D] [Algebra (Localization.Away f') D] :
    prodScheme c' π 𝒥 D ⟶ (restrictGrpObj D 𝒥).left :=
  pullback.snd (relπ c' π (algebraMap (Localization.Away f') D)) (restrictGrpObj D 𝒥).hom

/-- The `L`-point of `𝒥_D` attached to `γ`, `b`. -/
def ptX (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    Spec (CommRingCat.of L) ⟶ (restrictGrpObj D 𝒥).left :=
  ((restrictPts' 𝒥 γ ψ hψ).symm b).left

theorem ptX_hom (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    ptX 𝒥 γ ψ hψ b ≫ (restrictGrpObj D 𝒥).hom = Spec.map (CommRingCat.ofHom γ) :=
  Over.w ((restrictPts' 𝒥 γ ψ hψ).symm b)

/-- `T_ψ ⟶ Y ×_X Spec L`. -/
def cmp (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    baseFibre c' π ψ ⟶ pullback (projY c' 𝒥 π D) (ptX 𝒥 γ ψ hψ b) :=
  pullback.lift (omega (π := π) c' 𝒥 γ ψ hψ b) (baseFibreπ c' π ψ) (omega_snd c' 𝒥 γ ψ hψ b)

theorem cmp_fst (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    cmp (π := π) c' 𝒥 γ ψ hψ b ≫ pullback.fst _ _ = omega (π := π) c' 𝒥 γ ψ hψ b :=
  pullback.lift_fst _ _ _

/-- `Y ×_X Spec L ⟶ T_ψ`. -/
def back (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    pullback (projY c' 𝒥 π D) (ptX 𝒥 γ ψ hψ b) ⟶ baseFibre c' π ψ :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst π _)
    (pullback.snd _ _) (by
      have h1 : pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D)) ≫
          c'.ι) ≫ π = relπ c' π (algebraMap (Localization.Away f') D) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D)) ≫ c'.ι) :=
        pullback.condition
      have h2 := pullback.condition (f := relπ c' π (algebraMap (Localization.Away f') D))
        (g := (restrictGrpObj D 𝒥).hom)
      have h3 := pullback.condition (f := projY c' 𝒥 π D) (g := ptX 𝒥 γ ψ hψ b)
      have h4 := ptX_hom 𝒥 γ ψ hψ b
      subst hψ
      simp only [Category.assoc]
      rw [h1, reassoc_of% h2]
      rw [reassoc_of% h3, reassoc_of% h4, ← Spec.map_comp_assoc]
      rfl)

theorem back_omega (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ) :
    back (π := π) c' 𝒥 γ ψ hψ b ≫ omega (π := π) c' 𝒥 γ ψ hψ b = pullback.fst _ _ := by
  have h2 := pullback.condition (f := relπ c' π (algebraMap (Localization.Away f') D))
    (g := (restrictGrpObj D 𝒥).hom)
  have h3 := pullback.condition (f := projY c' 𝒥 π D) (g := ptX 𝒥 γ ψ hψ b)
  have h4 := ptX_hom 𝒥 γ ψ hψ b
  have bf : back (π := π) c' 𝒥 γ ψ hψ b ≫ baseFibreι c' π ψ =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst π _ := pullback.lift_fst _ _ _
  have bs : back (π := π) c' 𝒥 γ ψ hψ b ≫ baseFibreπ c' π ψ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, omega_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, omegaAux, pullback.lift_fst, bf]
      simp
    · rw [Category.assoc, omegaAux, pullback.lift_snd, reassoc_of% bs, Category.assoc, h2, ← h4,
        ← Category.assoc _ _ (restrictGrpObj D 𝒥).hom, ← h3]
      simp
  · rw [Category.assoc, omega_snd, reassoc_of% bs]
    exact h3.symm

/-- `N = β₁^*PB - β₂^*PB` on `Y_D`. -/
def Ndiff {B : Type u} [CommRing B] [Algebra (Localization.Away f') B]
    (PB : (prodScheme c' π 𝒥 B).picardGroup) (β₁ β₂ : B →ₐ[Localization.Away f'] D) :
    (prodScheme c' π 𝒥 D).picardGroup :=
  pullbackPicardHom (prodMap c' 𝒥 β₁) PB - pullbackPicardHom (prodMap c' 𝒥 β₂) PB

theorem clsFor_sub {B : Type u} [CommRing B] [Algebra (Localization.Away f') B]
    (PB : (prodScheme c' π 𝒥 B).picardGroup) (β₁ β₂ : B →ₐ[Localization.Away f'] D)
    (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ)
    (hψ₁ : (γ.comp β₁.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
    (hψ₂ : (γ.comp β₂.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB (γ.comp β₁.toRingHom) ψ hψ₁ b -
        clsFor c' π 𝒥 PB (γ.comp β₂.toRingHom) ψ hψ₂ b =
      pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ b) (Ndiff c' 𝒥 PB β₁ β₂) := by
  rw [clsFor_eq c' 𝒥 PB β₁ γ ψ hψ hψ₁ b, clsFor_eq c' 𝒥 PB β₂ γ ψ hψ hψ₂ b, Ndiff, map_sub]

theorem omega_zero_iff (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hψ : γ.comp (algebraMap (Localization.Away f') D) = ψ) (b : PtsAt 𝒥 ψ)
    (N : (prodScheme c' π 𝒥 D).picardGroup) :
    pullbackPicardHom (omega (π := π) c' 𝒥 γ ψ hψ b) N = 0 ↔
      pullbackPicardHom (pullback.fst (projY c' 𝒥 π D) (ptX 𝒥 γ ψ hψ b)) N = 0 := by
  constructor
  · intro h
    rw [← back_omega (π := π) c' 𝒥 γ ψ hψ b, pullbackPicardHom_comp_apply, h, map_zero]
  · intro h
    rw [← cmp_fst (π := π) c' 𝒥 γ ψ hψ b, pullbackPicardHom_comp_apply, h, map_zero]

theorem exists_pt {K : Type u} [Field K] (x : Spec (CommRingCat.of K) ⟶ (restrictGrpObj D 𝒥).left) :
    ∃ (γ : D →+* K) (b : PtsAt 𝒥 (γ.comp (algebraMap (Localization.Away f') D))),
      ptX 𝒥 γ _ rfl b = x := by
  obtain ⟨g, hg⟩ : ∃ g : D →+* K, x ≫ (restrictGrpObj D 𝒥).hom = Spec.map (CommRingCat.ofHom g) :=
    ⟨(Spec.preimage (x ≫ (restrictGrpObj D 𝒥).hom)).hom, (Spec.map_preimage _).symm⟩
  refine ⟨g, (restrictPts' 𝒥 g _ rfl) (Over.homMk x hg), ?_⟩
  simp [ptX]

end Fibre

section RegFib

theorem abelianScheme_smooth {W : Scheme.{u}} (G : Over W) [GrpObj G] [IsAbelianScheme G] :
    Smooth G.hom := by
  haveI : Flat G.hom := inferInstance
  haveI : LocallyOfFinitePresentation G.hom := inferInstance
  refine Smooth.of_smooth_fiberToSpecResidueField G.hom fun x => ?_
  have hv := IsAbelianScheme.fibre_isAbelianVariety (G := G) x
  exact @Stacks.Groupoids.smooth_hom (W.residueField x) _
    ((Over.pullback (W.fromSpecResidueField x)).mapGrp.obj (.mk G)).X
    ((Over.pullback (W.fromSpecResidueField x)).mapGrp.obj (.mk G)).grp hv

section

variable [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
  {D : Type u} [CommRing D] [Algebra (Localization.Away f') D]

theorem restrict_hom_eq : (restrictGrpObj D 𝒥).hom = pullback.snd 𝒥.hom (specAlg _ D) := rfl

instance restrict_abelian : IsAbelianScheme (restrictGrpObj D 𝒥) :=
  KLOS.Neron.Spec.R2.L6.Ab.isAbelianScheme_pullback (specAlg _ D) 𝒥

instance restrict_smooth : Smooth (restrictGrpObj D 𝒥).hom := by
  have h := abelianScheme_smooth 𝒥
  rw [restrict_hom_eq]
  haveI : Smooth 𝒥.hom := h
  exact inferInstanceAs (Smooth (pullback.snd 𝒥.hom (specAlg _ D)))

theorem fibre_isIntegral (s : Spec (CommRingCat.of D)) :
    IsIntegral ((restrictGrpObj D 𝒥).hom.fiber s) := by
  have hv := IsAbelianScheme.fibre_isAbelianVariety (G := restrictGrpObj D 𝒥) s
  have hgi : GeometricallyIntegral ((restrictGrpObj D 𝒥).hom.fiberToSpecResidueField s) :=
    hv.toGeometricallyIntegral
  have pb : IsPullback (𝟙 ((restrictGrpObj D 𝒥).hom.fiber s))
      ((restrictGrpObj D 𝒥).hom.fiberToSpecResidueField s)
      ((restrictGrpObj D 𝒥).hom.fiberToSpecResidueField s) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact hgi.geometrically_isIntegral _ _ _ pb

theorem isPreconnected_fibre (s : Spec (CommRingCat.of D)) :
    _root_.IsPreconnected ((restrictGrpObj D 𝒥).hom ⁻¹' {s}) := by
  haveI := fibre_isIntegral 𝒥 s
  haveI : ConnectedSpace ((restrictGrpObj D 𝒥).hom.fiber s) := inferInstance
  haveI : ConnectedSpace ↑((restrictGrpObj D 𝒥).hom ⁻¹' {s}) :=
    (Scheme.Hom.fiberHomeo (restrictGrpObj D 𝒥).hom s).surjective.connectedSpace
      (Scheme.Hom.fiberHomeo (restrictGrpObj D 𝒥).hom s).continuous
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance


theorem surjective_hom : Function.Surjective (restrictGrpObj D 𝒥).hom := by
  intro s
  haveI := fibre_isIntegral 𝒥 s
  obtain ⟨x⟩ := (inferInstance : Nonempty ((restrictGrpObj D 𝒥).hom.fiber s))
  exact ⟨(restrictGrpObj D 𝒥).hom.fiberι s x, by
    have : (restrictGrpObj D 𝒥).hom.fiberι s x ∈ (restrictGrpObj D 𝒥).hom ⁻¹' {s} := by
      rw [← Scheme.Hom.range_fiberι]; exact ⟨x, rfl⟩
    exact this⟩

theorem connectedSpace_X [IsDomain D] : ConnectedSpace (restrictGrpObj D 𝒥).left := by
  haveI : Nonempty (Spec (CommRingCat.of D)) := inferInstance
  have hne : Nonempty (restrictGrpObj D 𝒥).left :=
    ⟨(surjective_hom 𝒥 (Classical.arbitrary _)).choose⟩
  have hpre : PreconnectedSpace (restrictGrpObj D 𝒥).left := by
    refine preconnectedSpace_iff_clopen.2 fun Z hZ => ?_
    have hopen : IsOpenMap (restrictGrpObj D 𝒥).hom := Scheme.Hom.isOpenMap _
    have hclosed : IsClosedMap (restrictGrpObj D 𝒥).hom := Scheme.Hom.isClosedMap _
    have hc : IsClopen ((restrictGrpObj D 𝒥).hom '' Z) := ⟨hclosed Z hZ.1, hopen Z hZ.2⟩
    rcases isClopen_iff.1 hc with h0 | h1
    · left; exact Set.image_eq_empty.1 h0
    · right
      refine Set.eq_univ_of_forall fun x => ?_
      have hx : (restrictGrpObj D 𝒥).hom x ∈ (restrictGrpObj D 𝒥).hom '' Z := by rw [h1]; trivial
      obtain ⟨z, hz, hzx⟩ := hx
      have := (isPreconnected_fibre 𝒥 ((restrictGrpObj D 𝒥).hom x)).subset_isClopen hZ
        ⟨z, hzx, hz⟩
      exact this rfl
  exact @ConnectedSpace.mk _ _ hpre hne


end

section Fib

variable {D : Type u} [CommRing D] [Algebra (Localization.Away f') D]

theorem projY_geomConn (h : Setting k U T j π) :
    GeometricallyConnected (projY c' 𝒥 π D) := by
  refine ⟨fun K _ y Z fst snd hpb => ?_⟩
  have h2 := IsPullback.paste_horiz hpb
    (IsPullback.of_hasPullback (relπ c' π (algebraMap (Localization.Away f') D))
      (restrictGrpObj D 𝒥).hom)
  have h3 := IsPullback.paste_horiz h2
    (IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D)) ≫ c'.ι))
  haveI := h.connected K ((y ≫ (restrictGrpObj D 𝒥).hom) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D)) ≫ c'.ι))
  exact (Scheme.homeoOfIso h3.isoPullback).symm.surjective.connectedSpace
    (Scheme.homeoOfIso h3.isoPullback).symm.continuous

variable [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]

theorem regularFibration_prod' (h : Setting k U T j π) [IsDomain D] [IsRegularRing D] :
    RegularFibration (projY c' 𝒥 π D) := by
  haveI : IsNoetherianRing D := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of D)) := inferInstance
  haveI : LocallyOfFiniteType (restrictGrpObj D 𝒥).hom := by
    have : LocallyOfFinitePresentation (restrictGrpObj D 𝒥).hom := inferInstance
    infer_instance
  haveI : IsLocallyNoetherian (restrictGrpObj D 𝒥).left :=
    LocallyOfFiniteType.isLocallyNoetherian (restrictGrpObj D 𝒥).hom
  have hreg : IsRegular (restrictGrpObj D 𝒥).left :=
    isRegular_of_smooth_over_regular (R := D) (restrictGrpObj D 𝒥).hom
  haveI : IsNormal (restrictGrpObj D 𝒥).left := isNormal_of_isRegular _ hreg
  haveI := connectedSpace_X 𝒥 (D := D)
  haveI hint : IsIntegral (restrictGrpObj D 𝒥).left := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : SmoothOfRelativeDimension 1 (relπ c' π (algebraMap (Localization.Away f') D)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI : SmoothOfRelativeDimension 1 (projY c' 𝒥 π D) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback _ _) inferInstance
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI := projY_geomConn c' 𝒥 (D := D) h
  haveI : Smooth (projY c' 𝒥 π D) := SmoothOfRelativeDimension.smooth 1 _
  haveI : IsProper (restrictGrpObj D 𝒥).hom := inferInstance
  refine ⟨hint, inferInstance, ?_, hreg, inferInstance, ?_, ?_, fun s =>
    isIntegral_fiber_of_smooth_of_geometricallyConnected _ s⟩
  · haveI : QuasiCompact (restrictGrpObj D 𝒥).hom := inferInstance
    exact (quasiCompact_iff_compactSpace (restrictGrpObj D 𝒥).hom).1 inferInstance
  · exact inferInstance
  · haveI : IsSeparated π := inferInstance
    haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
    haveI : QuasiSeparated (relπ c' π (algebraMap (Localization.Away f') D)) :=
      inferInstanceAs (QuasiSeparated (pullback.snd _ _))
    exact inferInstanceAs (QuasiSeparated (pullback.snd _ _))

end Fib

theorem evalAlg_eq (R : CommRingCat.{u}) {X : Scheme.{u}} (g : X ⟶ Spec R) (x : X)
    (φ : R ⟶ X.residueField x) (h : Spec.map φ = X.fromSpecResidueField x ≫ g) :
    φ = (Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ X.Γevaluation x := by
  apply Spec.map_injective
  rw [h]
  have h1 : Spec.map (X.Γevaluation x) = X.fromSpecResidueField x ≫ X.toSpecΓ := by
    simp only [Scheme.Γevaluation, Scheme.fromSpecResidueField, Scheme.evaluation, Spec.map_comp,
      Category.assoc, Scheme.fromSpecStalk_toSpecΓ]
  simp only [Spec.map_comp, h1]
  have h2 : X.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec R).toSpecΓ := by
    exact Eq.symm (Scheme.toSpecΓ_naturality g)
  have h3 : (Spec R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv = 𝟙 _ := by
    simp
  simp only [Category.assoc]
  rw [← Category.assoc X.toSpecΓ, h2]
  simp only [Category.assoc, h3, Category.comp_id]


end RegFib

section Core

variable [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
  {B D : Type u} [CommRing B] [Algebra (Localization.Away f') B] [CommRing D]
  [Algebra (Localization.Away f') D]

/-- **(EXTERNAL-1)** `Y_D → 𝒥_D` is a smooth relative curve over a regular integral Noetherian
scheme with integral fibres: `𝒥_D` is smooth over the regular scheme `Spec D`
(`AlgebraicGeometry.isRegular_of_smooth_over_regular`), integral since flat over `Spec D` with
geometrically integral fibres; the fibres of `Y_D → 𝒥_D` are base changes of fibres of `π`
(geometrically connected + smooth ⇒ geometrically integral). -/
theorem regularFibration_prod (h : Setting k U T j π) [IsDomain D] [IsRegularRing D]
    [Algebra.FiniteType (Localization.Away f') D]
    (hinj : Function.Injective (algebraMap (Localization.Away f') D)) :
    RegularFibration (projY c' 𝒥 π D) :=
  regularFibration_prod' c' 𝒥 h

/-- **(EXTERNAL-2)** The generic point of `𝒥_D` lies over the generic point of `Spec D`
(flatness), hence over the generic point of `Spec A'` (`A' → D` injective), and its residue field
is essentially of finite type over `A'`. -/
theorem generic_point_good (h : Setting k U T j π) [IsDomain D] [IsRegularRing D]
    [Algebra.FiniteType (Localization.Away f') D]
    (hinj : Function.Injective (algebraMap (Localization.Away f') D))
    [IsIntegral (restrictGrpObj D 𝒥).left]
    (γ : D →+* (restrictGrpObj D 𝒥).left.residueField (genericPoint (restrictGrpObj D 𝒥).left))
    (b : PtsAt 𝒥 (γ.comp (algebraMap (Localization.Away f') D)))
    (hb : ptX 𝒥 γ _ rfl b =
      (restrictGrpObj D 𝒥).left.fromSpecResidueField (genericPoint _)) :
    Function.Injective (γ.comp (algebraMap (Localization.Away f') D)) ∧
      EssFT (γ.comp (algebraMap (Localization.Away f') D)) := by
  have hγ : Spec.map (CommRingCat.ofHom γ) = (restrictGrpObj D 𝒥).left.fromSpecResidueField
      (genericPoint (restrictGrpObj D 𝒥).left) ≫ (restrictGrpObj D 𝒥).hom := by
    rw [← hb]; exact (ptX_hom 𝒥 γ _ rfl b).symm
  have hker : Function.Injective γ := by
    haveI : (⊥ : Ideal D).IsPrime := inferInstance
    let y0 : Spec (CommRingCat.of D) := ⟨⊥, inferInstance⟩
    obtain ⟨z, hz⟩ := surjective_hom 𝒥 y0
    have h1 : (restrictGrpObj D 𝒥).hom (genericPoint (restrictGrpObj D 𝒥).left) ⤳ y0 := by
      rw [← hz]
      exact (genericPoint_specializes z).map (restrictGrpObj D 𝒥).hom.continuous
    have h2 : ((restrictGrpObj D 𝒥).hom (genericPoint (restrictGrpObj D 𝒥).left)).asIdeal ≤ ⊥ :=
      (PrimeSpectrum.le_iff_specializes _ _).2 h1
    let pt : Spec ((restrictGrpObj D 𝒥).left.residueField (genericPoint (restrictGrpObj D 𝒥).left)) :=
      ⟨⊥, inferInstance⟩
    have h3 : (Spec.map (CommRingCat.ofHom γ)) pt =
        (restrictGrpObj D 𝒥).hom (genericPoint (restrictGrpObj D 𝒥).left) := by
      rw [hγ]
      show (restrictGrpObj D 𝒥).hom ((restrictGrpObj D 𝒥).left.fromSpecResidueField
        (genericPoint (restrictGrpObj D 𝒥).left) pt) = _
      rw [Scheme.fromSpecResidueField_apply]
    have h4 : (RingHom.ker γ) = ((restrictGrpObj D 𝒥).hom (genericPoint (restrictGrpObj D 𝒥).left)).asIdeal := by
      rw [← h3]; rfl
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ RingHom.ker γ := ha
    rw [h4] at this
    exact h2 this
  refine ⟨hker.comp hinj, ?_⟩
  haveI : LocallyOfFiniteType (restrictGrpObj D 𝒥).hom := by
    have : LocallyOfFinitePresentation (restrictGrpObj D 𝒥).hom := inferInstance
    infer_instance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)
  let g : (restrictGrpObj D 𝒥).left ⟶ Spec (CommRingCat.of (Localization.Away f')) :=
    (restrictGrpObj D 𝒥).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D))
  haveI : LocallyOfFiniteType g := inferInstance
  have hψ : Spec.map (CommRingCat.ofHom (γ.comp (algebraMap (Localization.Away f') D))) =
      (restrictGrpObj D 𝒥).left.fromSpecResidueField (genericPoint (restrictGrpObj D 𝒥).left) ≫ g := by
    show Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') D) ≫ CommRingCat.ofHom γ) = _
    rw [Spec.map_comp, hγ, Category.assoc]
  have heq := evalAlg_eq (CommRingCat.of (Localization.Away f')) g _ _ hψ
  have key := essFiniteType_residueField (CommRingCat.of (Localization.Away f')) g
    (genericPoint (restrictGrpObj D 𝒥).left)
  have hcomp : ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f'))).inv ≫ g.appTop ≫
      (restrictGrpObj D 𝒥).left.Γevaluation (genericPoint (restrictGrpObj D 𝒥).left)).hom =
      γ.comp (algebraMap (Localization.Away f') D) := by
    rw [← heq]; rfl
  unfold EssFT
  rw [← hcomp]
  exact key


/-- **The core**: generic ⟹ everywhere for two maps `β₁, β₂ : B → D` over `A'`, `D` a regular
domain of finite type over `A'` (with `A' → D` injective). -/
theorem core (h : Setting k U T j π) (PB : (prodScheme c' π 𝒥 B).picardGroup)
    [IsDomain D] [IsRegularRing D] [Algebra.FiniteType (Localization.Away f') D]
    (hinj : Function.Injective (algebraMap (Localization.Away f') D))
    (β₁ β₂ : B →ₐ[Localization.Away f'] D)
    (hgen : ∀ {L : Type u} [Field L] (γ : D →+* L) (ψ : Localization.Away f' →+* L)
        (hβ : (γ.comp β₁.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
        (hβ' : (γ.comp β₂.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ),
        Function.Injective ψ → EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 PB (γ.comp β₁.toRingHom) ψ hβ b =
            clsFor c' π 𝒥 PB (γ.comp β₂.toRingHom) ψ hβ' b)
    {L : Type u} [Field L] (γ : D →+* L) (ψ : Localization.Away f' →+* L)
    (hβ : (γ.comp β₁.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
    (hβ' : (γ.comp β₂.toRingHom).comp (algebraMap (Localization.Away f') B) = ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB (γ.comp β₁.toRingHom) ψ hβ b =
      clsFor c' π 𝒥 PB (γ.comp β₂.toRingHom) ψ hβ' b := by
  have hp := regularFibration_prod c' 𝒥 h (D := D) hinj
  haveI := hp.isIntegral
  have hcomm : ∀ (β : B →ₐ[Localization.Away f'] D) {L' : Type u} [CommRing L'] (γ' : D →+* L'),
      (γ'.comp β.toRingHom).comp (algebraMap (Localization.Away f') B) =
        γ'.comp (algebraMap (Localization.Away f') D) := fun β {L'} _ γ' => by
    rw [RingHom.comp_assoc]; congr 1; ext x; exact β.commutes x
  set X := (restrictGrpObj D 𝒥).left with hX
  set N := Ndiff c' 𝒥 PB β₁ β₂ with hN
  -- generic point
  obtain ⟨γ₀, b₀, hb₀⟩ := exists_pt 𝒥 (D := D) (X.fromSpecResidueField (genericPoint X))
  obtain ⟨hinj₀, hess₀⟩ := generic_point_good 𝒥 h hinj γ₀ b₀ hb₀
  have e₁ := hgen γ₀ _ (hcomm β₁ γ₀) (hcomm β₂ γ₀) hinj₀ hess₀ b₀
  have z₀ : pullbackPicardHom (omega (π := π) c' 𝒥 γ₀ _ rfl b₀) N = 0 := by
    rw [hN, ← clsFor_sub c' 𝒥 PB β₁ β₂ γ₀ _ rfl (hcomm β₁ γ₀) (hcomm β₂ γ₀) b₀, e₁, sub_self]
  have z₁ := (omega_zero_iff c' 𝒥 γ₀ _ rfl b₀ N).1 z₀
  rw [hb₀] at z₁
  have z₂ := pic_trivial_on_fibres_general hp (X.fromSpecResidueField (genericPoint X))
    ⟨Iso.refl _, (Category.id_comp _).symm⟩ N z₁ (ptX 𝒥 γ ψ ((hcomm β₁ γ).symm.trans hβ) b)
  have z₃ := (omega_zero_iff c' 𝒥 γ ψ ((hcomm β₁ γ).symm.trans hβ) b N).2 z₂
  have := clsFor_sub c' 𝒥 PB β₁ β₂ γ ψ ((hcomm β₁ γ).symm.trans hβ) hβ hβ' b
  rw [z₃] at this
  exact sub_eq_zero.1 this

end Core

