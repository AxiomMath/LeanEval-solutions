module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadAVDiagram

set_option maxSynthPendingDepth 3

/-!
# V1: sections over `kbar ⊗ A` descend to a finite subextension

Direct version of N1 in the orientation `L ⊗[k] A` used by `Sec`: the ring `kbar ⊗[k] A` is the
filtered colimit of `K ⊗[k] A` over the finite subextensions `K ⊆ kbar` (`FinSub`), so
`Spec (kbar ⊗ A)` is the limit of the `Spec (K ⊗ A)` and a section of a locally finitely presented
`J'' → Spec A` over `kbar ⊗ A` comes from a finite stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct KLOS.Neron.Spec
  Polynomial

universe u

namespace KLOS.Descent.V1

variable (k A L : Type u) [Field k] [CommRing A] [Algebra k A] [Field L] [Algebra k L]

/-- `K ↦ K ⊗_k A` over the finite subextensions. -/
def tensorFun : FinSub k L ⥤ CommRingCat.{u} where
  obj K := CommRingCat.of (K.1 ⊗[k] A)
  map {K K'} h := CommRingCat.ofHom
    (Algebra.TensorProduct.map (IntermediateField.inclusion (leOfHom h)) (AlgHom.id k A)).toRingHom
  map_id K := by
    apply CommRingCat.hom_ext
    have : IntermediateField.inclusion (le_refl K.1) = AlgHom.id k K.1 := by ext; rfl
    simp [this, Algebra.TensorProduct.map_id]
  map_comp {K K' K''} f g := by
    apply CommRingCat.hom_ext
    have : IntermediateField.inclusion (leOfHom (f ≫ g)) =
        (IntermediateField.inclusion (leOfHom g)).comp (IntermediateField.inclusion (leOfHom f)) := by
      ext; rfl
    simp only [this, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    have h2 := Algebra.TensorProduct.map_comp (IntermediateField.inclusion (leOfHom g))
      (IntermediateField.inclusion (leOfHom f)) (AlgHom.id k A) (AlgHom.id k A)
    rw [AlgHom.comp_id] at h2
    rw [h2]
    rfl

/-- the cocone `K ⊗ A → L ⊗ A`. -/
def tensorCocone : Cocone (tensorFun k A L) where
  pt := CommRingCat.of (L ⊗[k] A)
  ι :=
  { app := fun K => CommRingCat.ofHom
      (Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k] L) (AlgHom.id k A)).toRingHom
    naturality := fun {K K'} h => by
      apply CommRingCat.hom_ext
      have h2 := Algebra.TensorProduct.map_comp (K'.1.val : K'.1 →ₐ[k] L)
        (IntermediateField.inclusion (leOfHom h)) (AlgHom.id k A) (AlgHom.id k A)
      rw [AlgHom.comp_id] at h2
      have : (K'.1.val : K'.1 →ₐ[k] L).comp (IntermediateField.inclusion (leOfHom h)) =
          (K.1.val : K.1 →ₐ[k] L) := by ext; rfl
      rw [this] at h2
      simp only [tensorFun, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact (congrArg AlgHom.toRingHom h2).symm }

theorem tensorCocone_app_apply (K : FinSub k L) (x : K.1 ⊗[k] A) :
    (tensorCocone k A L).ι.app K x =
      Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k] L) (AlgHom.id k A) x := rfl

theorem tensorCocone_injective (K : FinSub k L) :
    Function.Injective ((tensorCocone k A L).ι.app K) := by
  intro x y hxy
  have hxy' : Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k] L) (AlgHom.id k A) x =
      Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k] L) (AlgHom.id k A) y := hxy
  have hinj : Function.Injective (LinearMap.rTensor A (K.1.val : K.1 →ₐ[k] L).toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  exact hinj hxy'

theorem tensorCocone_map_apply {K K' : FinSub k L} (h : K ≤ K') (y : K.1 ⊗[k] A) :
    (tensorCocone k A L).ι.app K' ((tensorFun k A L).map (homOfLE h) y) =
      (tensorCocone k A L).ι.app K y := by
  have := (tensorCocone k A L).w (homOfLE h)
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ) y) this

theorem tensorCocone_surj [Algebra.IsAlgebraic k L] (x : L ⊗[k] A) :
    ∃ (K : FinSub k L) (y : K.1 ⊗[k] A), (tensorCocone k A L).ι.app K y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⟨⊥, inferInstance⟩, 0, map_zero _⟩
  | tmul w a =>
    refine ⟨⟨IntermediateField.adjoin k {w}, ?_⟩,
      ⟨w, IntermediateField.mem_adjoin_simple_self k w⟩ ⊗ₜ a, rfl⟩
    exact IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  | add x y hx hy =>
    obtain ⟨S, u, hu⟩ := hx
    obtain ⟨T, v, hv⟩ := hy
    refine ⟨finSubSup k L S T, (tensorFun k A L).map (homOfLE (le_finSubSup_left k L S T)) u +
      (tensorFun k A L).map (homOfLE (le_finSubSup_right k L S T)) v, ?_⟩
    rw [map_add, tensorCocone_map_apply k A L, tensorCocone_map_apply k A L, hu, hv]
    rfl

/-- The cocone of `K ↦ K ⊗[k] A` over finite subextensions `K ⊆ L` is a colimit cocone in `CommRingCat` when `L / k` is algebraic. -/
def tensorCoconeIsColimit [Algebra.IsAlgebraic k L] : IsColimit (tensorCocone k A L) := by
  haveI : PreservesColimitsOfShape (FinSub k L) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FinSub k L) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨S, y, hy⟩ := tensorCocone_surj k A L x
    exact ⟨S, y, hy.symm⟩
  · intro S T x y hxy
    refine ⟨finSubSup k L S T, homOfLE (le_finSubSup_left k L S T),
      homOfLE (le_finSubSup_right k L S T), tensorCocone_injective k A L _ ?_⟩
    exact (tensorCocone_map_apply k A L (le_finSubSup_left k L S T) x).trans
      (hxy.trans (tensorCocone_map_apply k A L (le_finSubSup_right k L S T) y).symm)

/-- The diagram of schemes `K ↦ Spec (K ⊗[k] A)` over the finite subextensions `K` of `L / k`. -/
def specDiagram : (FinSub k L)ᵒᵖ ⥤ Scheme.{u} := (tensorFun k A L).op ⋙ Scheme.Spec

/-- The cone over `specDiagram` with vertex `Spec (L ⊗[k] A)`, obtained by applying `Spec` to the colimit cocone. -/
def specCone : Cone (specDiagram k A L) := Scheme.Spec.mapCone (tensorCocone k A L).op

/-- `specCone` is a limit cone when `L / k` is algebraic: `Spec (L ⊗ A)` is the limit of the `Spec (K ⊗ A)`. -/
def specConeIsLimit [Algebra.IsAlgebraic k L] : IsLimit (specCone k A L) :=
  isLimitOfPreserves Scheme.Spec (tensorCoconeIsColimit k A L).op

/-- `A → K ⊗ A`. -/
def baseHom (K : FinSub k L) : CommRingCat.of A ⟶ (tensorFun k A L).obj K :=
  CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] K.1 ⊗[k] A).toRingHom

/-- The morphism of diagrams `specDiagram ⟶ const (Spec A)` induced by the maps `A → K ⊗[k] A`. -/
def specDiagramToBase : specDiagram k A L ⟶
    (Functor.const (FinSub k L)ᵒᵖ).obj (Spec (CommRingCat.of A)) where
  app i := Spec.map (baseHom k A L i.unop)
  naturality {i j} f := by
    show Spec.map ((tensorFun k A L).map f.unop) ≫ Spec.map (baseHom k A L j.unop) =
      Spec.map (baseHom k A L i.unop) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1

instance (i j : (FinSub k L)ᵒᵖ) (f : i ⟶ j) : IsAffineHom ((specDiagram k A L).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map ((tensorFun k A L).map f.unop)))

instance (i : (FinSub k L)ᵒᵖ) : CompactSpace ((specDiagram k A L).obj i) :=
  inferInstanceAs (CompactSpace (Spec ((tensorFun k A L).obj i.unop)))

instance (i : (FinSub k L)ᵒᵖ) : QuasiSeparatedSpace ((specDiagram k A L).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec ((tensorFun k A L).obj i.unop)))

variable {k A L}

theorem spread_core_aux [Algebra.IsAlgebraic k L] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    [LocallyOfFinitePresentation J.hom]
    (s : PtsAt J (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom) :
    ∃ (i : (FinSub k L)ᵒᵖ) (g : (specDiagram k A L).obj i ⟶ J.left),
      (specCone k A L).π.app i ≫ g = s.left ∧
      g ≫ J.hom = (specDiagramToBase k A L).app i := by
  refine Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (specDiagram k A L)
    (specDiagramToBase k A L) J.hom (specCone k A L) (specConeIsLimit k A L) s.left ?_
  ext i
  have hs : s.left ≫ J.hom = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom) := by
    simpa using Over.w s
  show Spec.map ((tensorCocone k A L).ι.app i.unop) ≫ Spec.map (baseHom k A L i.unop) =
    Over.Hom.left s ≫ J.hom
  rw [hs, ← Spec.map_comp]
  congr 1

/-- Finite-stage form: a point over `L ⊗ A` of a locally finitely presented `J → Spec A` comes from
a point over `K ⊗ A` for some finite subextension `K`. -/
theorem spread_core [Algebra.IsAlgebraic k L] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    [LocallyOfFinitePresentation J.hom]
    (s : PtsAt J (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom) :
    ∃ (K : FinSub k L)
      (s' : PtsAt J (Algebra.TensorProduct.includeRight : A →ₐ[k] K.1 ⊗[k] A).toRingHom),
      s = PtsAt.map J (Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k] L) (AlgHom.id k A)).toRingHom
        (by ext; simp) s' := by
  obtain ⟨i, g, h1, h2⟩ := spread_core_aux J s
  refine ⟨i.unop, Over.homMk g h2, ?_⟩
  apply Over.OverMorphism.ext
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Over.homMk_left, ptsHom]
  rw [← h1]
  rfl

end KLOS.Descent.V1

namespace KLOS.Descent

variable {k : Type u} [Field k]

theorem SecMap_comp (h : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J]
    {L L' L'' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] [Field L'']
    [Algebra k L''] (ι : L →ₐ[k] L') (ι' : L' →ₐ[k] L'') (s : Sec h J L) :
    SecMap h J ι' (SecMap h J ι s) = SecMap h J (ι'.comp ι) s := by
  simp only [SecMap, PtsAt.map_map]
  refine PtsAt.map_congr _ ?_ _ _ s
  have := Algebra.TensorProduct.map_comp ι' ι (AlgHom.id k (Localization.Away h))
    (AlgHom.id k (Localization.Away h))
  rw [AlgHom.comp_id] at this
  exact congrArg AlgHom.toRingHom this.symm

/-- **V1** (with the local finite presentation hypothesis and `k₁` finite over `k`). -/
theorem exists_G_descends_of_lfp (h : k[X])
    (J'' : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J'']
    [LocallyOfFinitePresentation J''.hom]
    (kbar : Type u) [Field kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    (G : Finset (Sec h J'' kbar)) (k₁ : IntermediateField k kbar) [FiniteDimensional k k₁] :
    ∃ (k₂ : IntermediateField k kbar) (_ : k₁ ≤ k₂) (_ : FiniteDimensional k k₂)
      (G' : Finset (Sec h J'' k₂)),
      ∀ g ∈ G, ∃ g' ∈ G', SecMap h J'' (IsScalarTower.toAlgHom k k₂ kbar) g' = g := by
  classical
  have key : ∀ g : Sec h J'' kbar, ∃ (K : FinSub k kbar) (s' : Sec h J'' K.1),
      SecMap h J'' (K.1.val : K.1 →ₐ[k] kbar) s' = g := fun g => by
    obtain ⟨K, s', hs⟩ := V1.spread_core (A := Localization.Away h) (L := kbar) J'' g
    exact ⟨K, s', hs.symm⟩
  choose K s' hs using key
  have hfin : FiniteDimensional k (k₁ ⊔ G.sup (fun g => (K g).1) : IntermediateField k kbar) := by
    haveI : FiniteDimensional k (G.sup (fun g => (K g).1) : IntermediateField k kbar) := by
      refine Finset.sup_induction (p := fun F : IntermediateField k kbar => FiniteDimensional k F)
        inferInstance (fun a ha b hb => ?_) (fun g _ => (K g).2)
      haveI := ha; haveI := hb
      exact IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨k₂, hk₁, hle, hfin⟩ : ∃ k₂ : IntermediateField k kbar, k₁ ≤ k₂ ∧
      (∀ g ∈ G, (K g).1 ≤ k₂) ∧ FiniteDimensional k k₂ :=
    ⟨_, le_sup_left, fun g hg => le_sup_of_le_right (Finset.le_sup (f := fun g => (K g).1) hg),
      hfin⟩
  let f : {g // g ∈ G} → Sec h J'' k₂ := fun g =>
    SecMap h J'' (IntermediateField.inclusion (hle g.1 g.2)) (s' g.1)
  refine ⟨k₂, hk₁, hfin, G.attach.image f, fun g hg => ⟨f ⟨g, hg⟩,
    Finset.mem_image_of_mem f (Finset.mem_attach _ _), ?_⟩⟩
  show SecMap h J'' _ (SecMap h J'' (IntermediateField.inclusion (hle g hg)) (s' g)) = g
  rw [SecMap_comp]
  have : (IsScalarTower.toAlgHom k k₂ kbar).comp (IntermediateField.inclusion (hle g hg)) =
      (K g).1.val := by ext; rfl
  rw [this, hs]

end KLOS.Descent

end
