module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Torsor
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacterBaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Naturality of the Kummer character

For a `k`-algebra map `φ : A → A'` and a unit `f ∈ Aˣ`, the Kummer cover of `φ f` maps equivariantly
to the base change of the Kummer cover of `f` along `Spec φ`; hence the Kummer character of `φ f`
is the Kummer character of `f` composed with `π₁(Spec A') → π₁(Spec A)`
(`kummer_character_map`).  Modelled on `Stacks.ArtinSchreier.artinSchreierCharacter_map`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace DirichletWeylBound.CharSum.Kummer

variable (k : Type u) [Field k] [Fintype k] {A : Type u} [CommRing A] [Algebra k A] (f : Aˣ)
  {A' : Type u} [CommRing A'] [Algebra k A'] (φ : A →ₐ[k] A')

/-- The image of the Kummer unit. -/
abbrev mapUnit : A'ˣ := Units.map φ.toRingHom.toMonoidHom f

theorem map_poly_toRingHom : (poly k f).map φ.toRingHom = poly k (mapUnit k f φ) := by
  simp [poly, mapUnit]

/-- `A[z]/(z^{q-1} - f) → A'[z]/(z^{q-1} - φ f)`, `z ↦ z`. -/
def ringMap : KRing k f →+* KRing k (mapUnit k f φ) :=
  AdjoinRoot.map φ.toRingHom (poly k f) (poly k (mapUnit k f φ)) (map_poly_toRingHom k f φ).symm.dvd

@[simp]
theorem ringMap_root : ringMap k f φ (AdjoinRoot.root (poly k f)) =
    AdjoinRoot.root (poly k (mapUnit k f φ)) :=
  AdjoinRoot.map_root _ _ _ _

@[simp]
theorem ringMap_algebraMap (r : A) :
    ringMap k f φ (algebraMap A (KRing k f) r) = algebraMap A' (KRing k (mapUnit k f φ)) (φ r) :=
  AdjoinRoot.map_of φ.toRingHom (poly k f) (poly k (mapUnit k f φ)) _ r

theorem ringMap_comp_scale (u : kˣ) :
    (ringMap k f φ).comp (scale k f u).toRingHom =
      (scale k (mapUnit k f φ) u).toRingHom.comp (ringMap k f φ) := by
  apply AdjoinRoot.ringHom_ext
  · ext r
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show AdjoinRoot.of (poly k f) r = algebraMap A (KRing k f) r from rfl, AlgHom.commutes,
      ringMap_algebraMap, AlgHom.commutes]
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      scale_root, map_mul, ringMap_root]
    congr 1
    rw [IsScalarTower.algebraMap_apply k A (KRing k f), ringMap_algebraMap, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]

theorem specMap_ringMap_comp_coverHom :
    Spec.map (CommRingCat.ofHom (ringMap k f φ)) ≫ coverHom k f =
      coverHom k (mapUnit k f φ) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact ringMap_algebraMap k f φ r

/-- The equivariant morphism from the Kummer cover of `φ f` to the base change of that of `f`. -/
def coverBaseChangeHom :
    cover k (mapUnit k f φ) ⟶ (finiteEtaleBaseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj
      (cover k f) :=
  MorphismProperty.Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom (ringMap k f φ)))
    (coverHom k (mapUnit k f φ)) (specMap_ringMap_comp_coverHom k f φ)) (pullback.lift_snd _ _ _)

theorem coverScale_comp_coverBaseChangeHom (u : kˣ) :
    coverScale k (mapUnit k f φ) u ≫ coverBaseChangeHom k f φ =
      coverBaseChangeHom k f φ ≫
        (finiteEtaleBaseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
          (coverScale k f u) := by
  ext : 1
  have hf := pullback.lift_fst (Spec.map (CommRingCat.ofHom (ringMap k f φ)))
    (coverHom k (mapUnit k f φ)) (specMap_ringMap_comp_coverHom k f φ)
  have hs := pullback.lift_snd (Spec.map (CommRingCat.ofHom (ringMap k f φ)))
    (coverHom k (mapUnit k f φ)) (specMap_ringMap_comp_coverHom k f φ)
  have hb := finiteEtaleBaseChange_map_left_fst (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (coverScale k f u)
  have hb' : ((finiteEtaleBaseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
      (coverScale k f u)).left ≫
        pullback.snd (cover k f).hom (Spec.map (CommRingCat.ofHom φ.toRingHom)) =
      pullback.snd (cover k f).hom (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    pullback.lift_snd _ _ _
  have ht : Spec.map (CommRingCat.ofHom (scale k (mapUnit k f φ) u).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (ringMap k f φ)) =
      Spec.map (CommRingCat.ofHom (ringMap k f φ)) ≫
        Spec.map (CommRingCat.ofHom (scale k f u).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (ringMap_comp_scale k f φ u).symm
  apply pullback.hom_ext
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans (ht.trans
      ((congrArg (· ≫ _) hf).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hb).symm.trans (Category.assoc _ _ _).symm)))))).trans rfl
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans
      ((MorphismProperty.Over.w (coverScale k (mapUnit k f φ) u)).trans (hs.symm.trans
        ((congrArg (_ ≫ ·) hb').symm.trans (Category.assoc _ _ _).symm)))))

theorem torsorCover_character_map [ConnectedSpace (Spec (.of A))]
    [ConnectedSpace (Spec (.of A'))] (y : GeometricPoint (Spec (.of A')))
    (p₀ : (finiteEtaleFiberFunctor y).obj (cover k (mapUnit k f φ)))
    (σ : EtaleFundamentalGroup (Spec (.of A')) y) :
    (torsorCover k (mapUnit k f φ)).character y p₀ σ =
      (torsorCover k f).character (y.map (Spec.map (CommRingCat.ofHom φ.toRingHom)))
        (finiteEtaleFiberProjection (Spec.map (CommRingCat.ofHom φ.toRingHom)) y (cover k f)
          ((finiteEtaleFiberFunctor y).map (coverBaseChangeHom k f φ) p₀))
        (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom φ.toRingHom)) y σ) :=
  (TorsorCover.character_eq_of_hom (T₁ := torsorCover k (mapUnit k f φ))
    (T₂ := (torsorCover k f).baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (coverBaseChangeHom k f φ) (fun _a => coverScale_comp_coverBaseChangeHom k f φ _) y p₀ σ).trans
    (TorsorCover.baseChange_character (torsorCover k f)
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) y _ σ)

/-- **Naturality of the Kummer character**: the character of `φ f` is that of `f` composed with
`π₁(Spec A') → π₁(Spec A)`, read at any points of the fibres. -/
theorem character_map [ConnectedSpace (Spec (.of A))] [ConnectedSpace (Spec (.of A'))]
    (y : GeometricPoint (Spec (.of A')))
    (p₀' : (finiteEtaleFiberFunctor y).obj (cover k (mapUnit k f φ)))
    (p₀ : (finiteEtaleFiberFunctor (y.map (Spec.map (CommRingCat.ofHom φ.toRingHom)))).obj
      (cover k f)) (σ : EtaleFundamentalGroup (Spec (.of A')) y) :
    character k (mapUnit k f φ) y p₀' σ =
      character k f (y.map (Spec.map (CommRingCat.ofHom φ.toRingHom))) p₀
        (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom φ.toRingHom)) y σ) := by
  rw [character_eq k f (y.map (Spec.map (CommRingCat.ofHom φ.toRingHom))) p₀
    (finiteEtaleFiberProjection (Spec.map (CommRingCat.ofHom φ.toRingHom)) y (cover k f)
      ((finiteEtaleFiberFunctor y).map (coverBaseChangeHom k f φ) p₀'))]
  simp only [character, MonoidHom.comp_apply]
  exact congrArg _ (torsorCover_character_map k f φ y p₀' σ)

/-- The Kummer character depends only on the unit (not on the chosen fibre point). -/
theorem character_congr [ConnectedSpace (Spec (.of A))] {f f' : Aˣ} (h : f = f')
    (x : GeometricPoint (Spec (.of A))) (p : (finiteEtaleFiberFunctor x).obj (cover k f))
    (p' : (finiteEtaleFiberFunctor x).obj (cover k f')) :
    character k f x p = character k f' x p' := by
  subst h
  exact character_eq k f x p p'

end DirichletWeylBound.CharSum.Kummer
