module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs

set_option maxSynthPendingDepth 3

/-!
# Points of a base-changed group scheme (base change adjunction as a group isomorphism)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open CategoryTheory.Functor

universe u

namespace KLOS.MordellWeil.Weak.Spreading

section general

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Over Y) [GrpObj G]

instance pbGrp : GrpObj ((Over.pullback f).obj G) := ((Over.pullback f).mapGrp.obj (.mk G)).grp

theorem pb_mul_proj :
    (μ[(Over.pullback f).obj G]).left ≫ pullback.fst G.hom f =
      pullback.map ((Over.pullback f).obj G).hom ((Over.pullback f).obj G).hom G.hom G.hom
        (pullback.fst G.hom f) (pullback.fst G.hom f) f (by simp [pullback.condition])
        (by simp [pullback.condition]) ≫ μ[G].left := by
  change ((LaxMonoidal.μ (Over.pullback f) G G) ≫ (Over.pullback f).map μ[G]).left ≫ _ = _
  rw [Over.comp_left, Category.assoc]
  have h1 : ((Over.pullback f).map μ[G]).left ≫ pullback.fst G.hom f =
      pullback.fst (G ⊗ G).hom f ≫ μ[G].left := by
    simp
  have h2 : Over.Hom.left (LaxMonoidal.μ (Over.pullback f) G G) ≫ pullback.fst (G ⊗ G).hom f =
      pullback.map ((Over.pullback f).obj G).hom ((Over.pullback f).obj G).hom G.hom G.hom
        (pullback.fst G.hom f) (pullback.fst G.hom f) f (by simp [pullback.condition])
        (by simp [pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      simp only [pullback.map, pullback.lift_fst, pullback.lift_snd]
      exact Over.μ_pullback_left_fst_fst (f := f) G G
    · rw [Category.assoc]
      simp only [pullback.map, pullback.lift_fst, pullback.lift_snd]
      exact Over.μ_pullback_left_fst_snd (f := f) G G
  rw [h1, ← Category.assoc, h2]

variable {f G}

theorem pbPts_left (Z : Over X) (s : Z ⟶ (Over.pullback f).obj G) :
    ((Over.map f).map s ≫ (Over.mapPullbackAdj f).counit.app G).left = s.left ≫ pullback.fst G.hom f := by
  simp

/-- The base change adjunction as a group isomorphism `Hom(Z, f^*G) ≅ Hom(f_! Z, G)`. -/
def pbPts (Z : Over X) : (Z ⟶ (Over.pullback f).obj G) ≃* ((Over.map f).obj Z ⟶ G) where
  toFun s := ((Over.mapPullbackAdj f).homEquiv Z G).symm s
  invFun t := (Over.mapPullbackAdj f).homEquiv Z G t
  left_inv s := by simp
  right_inv t := by simp
  map_mul' s t := by
    apply Over.OverMorphism.ext
    simp only [Adjunction.homEquiv_counit]
    rw [pbPts_left, Hom.mul_def, Hom.mul_def, Over.comp_left, Over.comp_left, Category.assoc,
      pb_mul_proj, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [pullback.map, pbPts_left]
    · simp [pullback.map, pbPts_left]

/-- Precomposition with an isomorphism is a group isomorphism on `Hom(-, G)`. -/
def precompIso {Z₁ Z₂ : Over Y} (e : Z₁ ≅ Z₂) : (Z₂ ⟶ G) ≃* (Z₁ ⟶ G) where
  toFun a := e.hom ≫ a
  invFun a := e.inv ≫ a
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by simp [Hom.mul_def, comp_lift_assoc]

end general

open KLOS.Neron.Spec (PtsAt)
open KLOS.MordellWeil.Weak

section pts

variable {K' : Type u} [Field K'] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂]
  [Algebra R₁ K'] [Algebra R₂ K'] [IsScalarTower R₁ R₂ K']
  (𝒢 : Over (Spec (.of R₁))) [GrpObj 𝒢] {T T' : Type u} [CommRing T] [CommRing T']

/-- `𝒢|_{R₂}(T) ≅ 𝒢(T)` for `ψ : R₂ → T` (base change adjunction). -/
def restrictPts (ψ : R₂ →+* T) :
    PtsAt (restrictGrpObj R₂ 𝒢) ψ ≃* PtsAt 𝒢 (ψ.comp (algebraMap R₁ R₂)) :=
  (pbPts (f := specAlg R₁ R₂) (G := 𝒢)
      (Over.mk (Spec.map (CommRingCat.ofHom ψ)))).trans
    (precompIso (G := 𝒢)
      (Over.isoMk (Iso.refl _) (by
        simp only [Over.mk_left, Functor.id_obj, Functor.const_obj_obj, Iso.refl_hom, Over.mk_hom,
          Category.id_comp]
        show Spec.map _ ≫ specAlg R₁ R₂ = _
        rw [specAlg, ← Spec.map_comp]
        rfl)))

theorem restrictPts_left {ψ : R₂ →+* T}
    (w : Over.mk (Spec.map (CommRingCat.ofHom ψ)) ⟶ (Over.pullback (specAlg R₁ R₂)).obj 𝒢) :
    (restrictPts 𝒢 ψ w).left = w.left ≫ pullback.fst 𝒢.hom (specAlg R₁ R₂) := by
  simp only [restrictPts, MulEquiv.trans_apply]
  change (_ ≫ ((Over.mapPullbackAdj (specAlg R₁ R₂)).homEquiv _ 𝒢).symm w).left = _
  rw [Over.comp_left, Adjunction.homEquiv_counit, pbPts_left]
  simp

theorem restrictPts_map {ψ : R₂ →+* T} {ψ' : R₂ →+* T'} (ρ : T →+* T') (hρ : ρ.comp ψ = ψ')
    (w : PtsAt (restrictGrpObj R₂ 𝒢) ψ) :
    restrictPts 𝒢 ψ' (PtsAt.map (restrictGrpObj R₂ 𝒢) ρ hρ w) =
      PtsAt.map 𝒢 ρ (by rw [← RingHom.comp_assoc, hρ]) (restrictPts 𝒢 ψ w) := by
  apply Over.OverMorphism.ext
  refine (restrictPts_left (R₂ := R₂) (ψ := ψ') 𝒢 _).trans ?_
  change (Spec.map (CommRingCat.ofHom ρ) ≫ w.left) ≫ _ =
    Spec.map (CommRingCat.ofHom ρ) ≫ (restrictPts 𝒢 ψ w).left
  rw [restrictPts_left (R₂ := R₂) (ψ := ψ) 𝒢 w]
  exact Category.assoc _ _ _

theorem modelHom_comp_algebraMap (T' : Type u) [CommRing T'] [Algebra K' T'] :
    (modelHomG K' R₂ T').comp (algebraMap R₁ R₂) = modelHomG K' R₁ T' := by
  ext x
  simp [modelHomG, ← IsScalarTower.algebraMap_apply]

/-- `restrictPts` with the target structure map presented by an equation. -/
def restrictPts' (ψ : R₂ →+* T) (ψ₁ : R₁ →+* T) (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁) :
    PtsAt (restrictGrpObj R₂ 𝒢) ψ ≃* PtsAt 𝒢 ψ₁ := by
  subst hψ
  exact restrictPts 𝒢 ψ

theorem restrictPts'_map {ψ : R₂ →+* T} {ψ' : R₂ →+* T'} {ψ₁ : R₁ →+* T} {ψ₁' : R₁ →+* T'}
    (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁)
    (hψ' : ψ'.comp (algebraMap R₁ R₂) = ψ₁')
    (ρ : T →+* T') (hρ : ρ.comp ψ = ψ') (hρ₁ : ρ.comp ψ₁ = ψ₁')
    (w : PtsAt (restrictGrpObj R₂ 𝒢) ψ) :
    restrictPts' 𝒢 ψ' ψ₁' hψ' (PtsAt.map (restrictGrpObj R₂ 𝒢) ρ hρ w) =
      PtsAt.map 𝒢 ρ hρ₁ (restrictPts' 𝒢 ψ ψ₁ hψ w) := by
  subst hψ hψ'
  exact restrictPts_map 𝒢 ρ hρ w

end pts

end KLOS.MordellWeil.Weak.Spreading

end
