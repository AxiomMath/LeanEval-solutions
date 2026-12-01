module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLeray

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The functorial connecting morphism of the truncation sequences of `RΓ_c`

For a bounded below complex `K` of étale sheaves of `Λ`-modules and `n : ℤ`, the short exact
sequence `0 → τ≤n τ≥n K → τ≥n K → Q_n K → 0` (`Q_n K` the cokernel, quasi-isomorphic to
`τ≥(n+1) K`) gives, after `RΓ_c(X_k̄, -)`, a long exact sequence of `Hⁱ_c`
(`Stacks.EtaleCohomology.exists_compactSupportTruncConnecting`) whose connecting morphism
`Hⁱ_c(τ≥(n+1) K) → H^{i+1}_c(τ≤n τ≥n K)` is *natural in `K`*.

## Strategy

`RΓ_c(X_k̄, -)` is (isomorphic to) `Q ⋙ Ψ` with `Ψ` a *triangulated* functor of bounded below
derived
categories (`compactSupportDerivedFunctor`, a composite of `mapDerivedCategoryPlus` of exact
functors
and of right derived functors).  A short exact sequence of bounded below complexes gives a
distinguished triangle in `D⁺` (`sesTriangle`), functorial in the sequence
(`sesTriangleMap`); applying `Ψ` and the homological functor `Hⁱ` gives the long exact sequence
with natural connecting morphism (`lesδ`).  The cokernel is made functorial by `cokSES`.

## Main results

* `DirichletWeylBound.CharSum.TruncConnecting.lesδ`: the natural connecting morphism of a
  functorial short exact sequence, with its exactness (`exists_exact_g_lesδ`,
  `exists_exact_δ_f`).
* `Stacks.EtaleCohomology.exists_compactSupportTruncConnecting`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open Stacks.Frobenius

universe u

namespace DirichletWeylBound.CharSum.TruncConnecting

attribute [local instance] HasDerivedCategory.standard

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- connecting morphism of a short exact sequence of bounded below complexes, in `D⁺`. -/
def sesPlusδ {S : ShortComplex (CochainComplex.Plus A)}
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact) :
    DerivedCategory.Plus.Q.obj S.X₃ ⟶ (DerivedCategory.Plus.Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage (DerivedCategory.triangleOfSESδ hS ≫
    (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app (DerivedCategory.Plus.Q.obj S.X₁))

/-- the triangle in `D⁺`. -/
def sesTriangle {S : ShortComplex (CochainComplex.Plus A)}
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact) : Triangle (DerivedCategory.Plus A) :=
  Triangle.mk (DerivedCategory.Plus.Q.map S.f) (DerivedCategory.Plus.Q.map S.g) (sesPlusδ hS)

lemma ι_map_sesPlusδ {S : ShortComplex (CochainComplex.Plus A)}
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact) :
    DerivedCategory.Plus.ι.map (sesPlusδ hS) ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Plus.Q.obj S.X₁) =
      DerivedCategory.triangleOfSESδ hS := by
  unfold sesPlusδ
  rw [Functor.map_preimage]
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

lemma sesTriangle_distinguished {S : ShortComplex (CochainComplex.Plus A)}
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact) :
    sesTriangle hS ∈ distTriang (DerivedCategory.Plus A) := by
  change DerivedCategory.Plus.ι.mapTriangle.obj _ ∈ distTriang (DerivedCategory A)
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (ι_map_sesPlusδ hS)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

/-- A morphism of short exact sequences induces a morphism of the triangles. -/
def sesTriangleMap {S₁ S₂ : ShortComplex (CochainComplex.Plus A)}
    (h₁ : (S₁.map (CochainComplex.Plus.ι A)).ShortExact)
    (h₂ : (S₂.map (CochainComplex.Plus.ι A)).ShortExact) (φ : S₁ ⟶ S₂) :
    sesTriangle h₁ ⟶ sesTriangle h₂ where
  hom₁ := DerivedCategory.Plus.Q.map φ.τ₁
  hom₂ := DerivedCategory.Plus.Q.map φ.τ₂
  hom₃ := DerivedCategory.Plus.Q.map φ.τ₃
  comm₁ := by
    dsimp [sesTriangle]
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁₂]
  comm₂ := by
    dsimp [sesTriangle]
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂₃]
  comm₃ := by
    dsimp only [sesTriangle, Triangle.mk_mor₃]
    apply DerivedCategory.Plus.ι.map_injective
    rw [← cancel_mono ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
      (DerivedCategory.Plus.Q.obj S₂.X₁))]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    erw [Functor.commShiftIso_hom_naturality]
    rw [← Category.assoc]
    erw [ι_map_sesPlusδ h₁]
    erw [ι_map_sesPlusδ h₂]
    exact DerivedCategory.triangleOfSESδ_naturality h₁ h₂
        ((CochainComplex.Plus.ι A).mapShortComplex.map φ)

section LES

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

lemma shift_plusHomologyFunctor (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor B 0).shift n = DerivedCategory.Plus.homologyFunctor B n :=
  rfl

variable (Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  {J : Type*} [Category* J] (S : J ⥤ ShortComplex (CochainComplex.Plus A))
  (hS : ∀ j, ((S.obj j).map (CochainComplex.Plus.ι A)).ShortExact)
  (E : CochainComplex.Plus A ⥤ DerivedCategory.Plus B)
  (e : E ≅ DerivedCategory.Plus.Q ⋙ Ψ) (i : ℤ)

/-- The triangle of `Ψ` applied to the triangle of the short exact sequence. -/
def lesTriangle (j : J) : Triangle (DerivedCategory.Plus B) :=
  Ψ.mapTriangle.obj (sesTriangle (hS j))

lemma lesTriangle_distinguished (j : J) : lesTriangle Ψ S hS j ∈ distTriang _ :=
  Ψ.map_distinguished _ (sesTriangle_distinguished (hS j))

/-- The natural connecting morphism, for `Q ⋙ Ψ`. -/
def lesδ0 : S ⋙ ShortComplex.π₃ ⋙ DerivedCategory.Plus.Q ⋙ Ψ ⋙
      DerivedCategory.Plus.homologyFunctor B i ⟶
    S ⋙ ShortComplex.π₁ ⋙ DerivedCategory.Plus.Q ⋙ Ψ ⋙
      DerivedCategory.Plus.homologyFunctor B (i + 1) where
  app j := (DerivedCategory.Plus.homologyFunctor B 0).homologySequenceδ
    (lesTriangle Ψ S hS j) i (i + 1) rfl
  naturality j j' u :=
    (DerivedCategory.Plus.homologyFunctor B 0).homologySequenceδ_naturality
      (Ψ.mapTriangle.map (sesTriangleMap (hS j) (hS j') (S.map u))) i (i + 1) rfl

/-- The natural connecting morphism. -/
def lesδ : S ⋙ ShortComplex.π₃ ⋙ E ⋙ DerivedCategory.Plus.homologyFunctor B i ⟶
    S ⋙ ShortComplex.π₁ ⋙ E ⋙ DerivedCategory.Plus.homologyFunctor B (i + 1) :=
  (Functor.isoWhiskerLeft (S ⋙ ShortComplex.π₃)
    (Functor.isoWhiskerRight e (DerivedCategory.Plus.homologyFunctor B i))).hom ≫
    lesδ0 Ψ S hS i ≫
  (Functor.isoWhiskerLeft (S ⋙ ShortComplex.π₁)
    (Functor.isoWhiskerRight e (DerivedCategory.Plus.homologyFunctor B (i + 1)))).inv

omit [Ψ.IsTriangulated] in
lemma lesδ_app (j : J) : (lesδ Ψ S hS E e i).app j =
    (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃) ≫
      (lesδ0 Ψ S hS i).app j ≫
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) := rfl

/-- exactness at `Hⁱ(E X₃)`. -/
lemma exists_exact_g_lesδ (j : J) :
    ∃ w : (DerivedCategory.Plus.homologyFunctor B i).map (E.map (S.obj j).g) ≫
        (lesδ Ψ S hS E e i).app j = 0,
      (ShortComplex.mk _ _ w).Exact := by
  set H := DerivedCategory.Plus.homologyFunctor B 0
  have hT := lesTriangle_distinguished Ψ S hS j
  have hex := H.homologySequence_exact₃ _ hT i (i + 1) rfl
  have key := H.comp_homologySequenceδ _ hT i (i + 1) rfl
  have c1 : (DerivedCategory.Plus.homologyFunctor B i).map (E.map (S.obj j).g) ≫
      (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃) =
      (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₂) ≫
      (DerivedCategory.Plus.homologyFunctor B i).map
          (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).g)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (e.hom.naturality (S.obj j).g)
  have key' : (DerivedCategory.Plus.homologyFunctor B i).map
      (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).g)) ≫ (lesδ0 Ψ S hS i).app j = 0 := key
  have w : (DerivedCategory.Plus.homologyFunctor B i).map (E.map (S.obj j).g) ≫
        (lesδ Ψ S hS E e i).app j = 0 := by
    rw [lesδ_app]
    calc _ = ((DerivedCategory.Plus.homologyFunctor B i).map (E.map (S.obj j).g) ≫
          (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃)) ≫
          (lesδ0 Ψ S hS i).app j ≫
            (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) :=
          (Category.assoc _ _ _).symm
      _ = ((DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₂) ≫
          (DerivedCategory.Plus.homologyFunctor B i).map
            (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).g))) ≫
          (lesδ0 Ψ S hS i).app j ≫
            (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) := by
          rw [c1]
      _ = (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₂) ≫
          ((DerivedCategory.Plus.homologyFunctor B i).map
            (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).g)) ≫ (lesδ0 Ψ S hS i).app j) ≫
            (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) := by
          exact (Category.assoc _ _ _).trans (congrArg
              (fun t => (DerivedCategory.Plus.homologyFunctor B i).map
            (e.hom.app (S.obj j).X₂) ≫ t) (Category.assoc
              ((DerivedCategory.Plus.homologyFunctor B i).map
                (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).g)))
              ((lesδ0 Ψ S hS i).app j)
              ((DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁))).symm)
      _ = 0 := by rw [key', zero_comp, comp_zero]
  refine ⟨w, ?_⟩
  refine (ShortComplex.exact_iff_of_iso ?_).2 hex
  refine ShortComplex.isoMk ((DerivedCategory.Plus.homologyFunctor B i).mapIso (e.app (S.obj j).X₂))
    ((DerivedCategory.Plus.homologyFunctor B i).mapIso (e.app (S.obj j).X₃))
    ((DerivedCategory.Plus.homologyFunctor B (i + 1)).mapIso (e.app (S.obj j).X₁)) ?_ ?_
  · exact c1.symm
  · change (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃) ≫
        (lesδ0 Ψ S hS i).app j = ((DerivedCategory.Plus.homologyFunctor B i).map
            (e.hom.app (S.obj j).X₃) ≫
        (lesδ0 Ψ S hS i).app j ≫
          (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁)) ≫
        (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.hom.app (S.obj j).X₁)
    erw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
    first | done | rfl

/-- exactness at `H^{i+1}(E X₁)`. -/
lemma exists_exact_δ_f (j : J) :
    ∃ w : (lesδ Ψ S hS E e i).app j ≫
        (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (E.map (S.obj j).f) = 0,
      (ShortComplex.mk _ _ w).Exact := by
  set H := DerivedCategory.Plus.homologyFunctor B 0
  have hT := lesTriangle_distinguished Ψ S hS j
  have hex := H.homologySequence_exact₁ _ hT i (i + 1) rfl
  have key := H.homologySequenceδ_comp _ hT i (i + 1) rfl
  have key' : (lesδ0 Ψ S hS i).app j ≫ (DerivedCategory.Plus.homologyFunctor B (i + 1)).map
      (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).f)) = 0 := key
  have c2 : (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) ≫
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (E.map (S.obj j).f) =
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map
        (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).f)) ≫
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (e.inv.naturality (S.obj j).f).symm
  have w : (lesδ Ψ S hS E e i).app j ≫
        (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (E.map (S.obj j).f) = 0 := by
    rw [lesδ_app]
    calc _ = (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃) ≫
          (lesδ0 Ψ S hS i).app j ≫
          ((DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₁) ≫
            (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (E.map (S.obj j).f)) :=
          (Category.assoc _ _ _).trans (congrArg (fun t =>
              (DerivedCategory.Plus.homologyFunctor B i).map
            (e.hom.app (S.obj j).X₃) ≫ t) (Category.assoc _ _ _))
      _ = (DerivedCategory.Plus.homologyFunctor B i).map (e.hom.app (S.obj j).X₃) ≫
          (lesδ0 Ψ S hS i).app j ≫
          ((DerivedCategory.Plus.homologyFunctor B (i + 1)).map
            (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).f)) ≫
          (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₂)) :=
          congrArg (fun t => (DerivedCategory.Plus.homologyFunctor B i).map
            (e.hom.app (S.obj j).X₃) ≫ (lesδ0 Ψ S hS i).app j ≫ t) c2
      _ = 0 := by
          have h3 : (lesδ0 Ψ S hS i).app j ≫ ((DerivedCategory.Plus.homologyFunctor B (i + 1)).map
            (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).f)) ≫
            (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.inv.app (S.obj j).X₂)) = 0 :=
            (Category.assoc _ _ _).symm.trans (by rw [key', zero_comp])
          erw [h3, comp_zero]
  refine ⟨w, ?_⟩
  refine (ShortComplex.exact_iff_of_iso ?_).2 hex
  refine ShortComplex.isoMk ((DerivedCategory.Plus.homologyFunctor B i).mapIso (e.app (S.obj j).X₃))
    ((DerivedCategory.Plus.homologyFunctor B (i + 1)).mapIso (e.app (S.obj j).X₁))
    ((DerivedCategory.Plus.homologyFunctor B (i + 1)).mapIso (e.app (S.obj j).X₂)) ?_ ?_
  · change (DerivedCategory.Plus.homologyFunctor B i).map
          (e.hom.app (S.obj j).X₃) ≫ (lesδ0 Ψ S hS i).app j =
        (lesδ Ψ S hS E e i).app j ≫ (DerivedCategory.Plus.homologyFunctor B (i + 1)).map
        (e.hom.app (S.obj j).X₁)
    rw [lesδ_app]
    erw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
    first | done | rfl
  · change (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.hom.app (S.obj j).X₁) ≫
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map
          (Ψ.map (DerivedCategory.Plus.Q.map (S.obj j).f)) =
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (E.map (S.obj j).f) ≫
      (DerivedCategory.Plus.homologyFunctor B (i + 1)).map (e.hom.app (S.obj j).X₂)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (e.hom.naturality (S.obj j).f).symm

end LES

section Cok

variable {A : Type*} [Category* A] [Abelian A]
  {J : Type*} [Category* J] {𝒢 𝒯 : J ⥤ CochainComplex.Plus A} (f : 𝒢 ⟶ 𝒯)
  [∀ j, Mono (f.app j).hom]

omit [∀ (j : J), Mono (f.app j).hom] in
lemma plus_cokernel (j : J) : CochainComplex.plus A (cokernel (f.app j).hom) := by
  obtain ⟨n, hn⟩ := (𝒯.obj j).property
  refine ⟨n, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have : Epi ((cokernel.π (f.app j).hom).f i) :=
    (HomologicalComplex.eval A (ComplexShape.up ℤ) i).map_epi _
  exact IsZero.of_epi ((cokernel.π (f.app j).hom).f i)
    ((𝒯.obj j).obj.isZero_of_isStrictlyGE n i hi)

/-- The cokernel of a monomorphism of functors to bounded below complexes, as a functor. -/
def cokSES : J ⥤ ShortComplex (CochainComplex.Plus A) where
  obj j := ShortComplex.mk (f.app j)
    (ObjectProperty.homMk (cokernel.π (f.app j).hom) : (𝒯.obj j) ⟶
        ⟨cokernel (f.app j).hom, plus_cokernel f j⟩)
    (ObjectProperty.hom_ext _ (cokernel.condition _))
  map {j j'} u := ShortComplex.homMk (𝒢.map u) (𝒯.map u)
    (ObjectProperty.homMk (cokernel.map (f.app j).hom (f.app j').hom (𝒢.map u).hom (𝒯.map u).hom
      (congrArg (fun t => t.hom) (f.naturality u).symm)))
    (f.naturality u)
    (ObjectProperty.hom_ext _ (by simp))
  map_id j := by
    refine ShortComplex.hom_ext _ _ (by simp) (by simp) (ObjectProperty.hom_ext _ ?_)
    refine (cancel_epi (cokernel.π (f.app _).hom)).1 ?_
    simp
  map_comp u v := by
    refine ShortComplex.hom_ext _ _ (by simp) (by simp) (ObjectProperty.hom_ext _ ?_)
    refine (cancel_epi (cokernel.π (f.app _).hom)).1 ?_
    simp

lemma cokSES_shortExact (j : J) :
    (((cokSES f).obj j).map (CochainComplex.Plus.ι A)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (f.app j).hom)
  · exact inferInstanceAs (Mono (f.app j).hom)
  · exact inferInstanceAs (Epi (cokernel.π (f.app j).hom))

end Cok

end DirichletWeylBound.CharSum.TruncConnecting

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- derived-category model of `compactSupportFrobeniusFunctor`. -/
def compactSupportDerivedFunctor :
    DerivedCategory.Plus (EtaleModules.{u, 0} Λ X) ⥤ DerivedCategory.Plus (ModuleCat.{u + 1} Λ) :=
  (etaleModuleExtensionByZero.{u, 0} Λ j.immersion).mapDerivedCategoryPlus ⋙
    (etaleModuleInverseImage.{u, 0} Λ (fieldBaseChangeProj (Over.mk j.toBase)
        kbar)).mapDerivedCategoryPlus ⋙
    etaleModuleDerivedDirectImage.{u, 0} Λ
      (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k kbar)) ⋙
    etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of kbar))

attribute [local instance] Stacks.ExactDerivedPlus.commShiftMapDerivedCategoryPlus
  Stacks.ExactDerivedPlus.isTriangulated_mapDerivedCategoryPlus
  Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
  Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus

instance : (compactSupportDerivedFunctor Λ f j kbar).CommShift ℤ := by
  have : PreservesFiniteLimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteColimits _ _
  unfold compactSupportDerivedFunctor
  infer_instance

instance : (compactSupportDerivedFunctor Λ f j kbar).IsTriangulated := by
  have : PreservesFiniteLimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteColimits _ _
  unfold compactSupportDerivedFunctor
  infer_instance

/-- `F ≅ Q ⋙ Ψ`. -/
def compactSupportFrobeniusFunctorIso :
    compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ≅
      DerivedCategory.Plus.Q ⋙ compactSupportDerivedFunctor Λ f j kbar := by
  have : PreservesFiniteLimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (etaleModuleInverseImage.{u, 0} Λ
      (fieldBaseChangeProj (Over.mk j.toBase) kbar)) :=
    etaleModuleInverseImage_preservesFiniteColimits _ _
  let E1 := etaleModuleExtensionByZero.{u, 0} Λ j.immersion
  let I := etaleModuleInverseImage.{u, 0} Λ (fieldBaseChangeProj (Over.mk j.toBase) kbar)
  let α : E1.mapCochainComplexPlus ⋙ (I.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ≅
      DerivedCategory.Plus.Q ⋙ (E1.mapDerivedCategoryPlus ⋙ I.mapDerivedCategoryPlus) :=
    (Functor.isoWhiskerLeft E1.mapCochainComplexPlus
      (Functor.mapDerivedCategoryPlusQIso I)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapDerivedCategoryPlusQIso E1).symm I.mapDerivedCategoryPlus ≪≫
    Functor.associator _ _ _
  exact Functor.isoWhiskerRight α (etaleModuleDerivedDirectImage.{u, 0} Λ
      (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k kbar)) ⋙
    etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of kbar)))

section Connecting

instance mono_ιGraded_app (n : ℤ) (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Mono ((CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X) n).app K).hom :=
  inferInstanceAs (Mono ((K.obj.truncGE n).ιTruncLE n))

/-- The short exact sequences `τ≤n τ≥n K → τ≥n K → coker`, functorially in `K`. -/
abbrev truncSES (n : ℤ) : CochainComplex.Plus (EtaleModules.{u, 0} Λ X) ⥤
    ShortComplex (CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :=
  DirichletWeylBound.CharSum.TruncConnecting.cokSES
      (CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X) n)

/-- The quotient map `τ≥n K ⟶ coker`. -/
def truncSESg (n : ℤ) : CochainComplex.Plus.truncGEFunctor (C := EtaleModules.{u, 0} Λ X) n ⟶
    truncSES.{u} Λ (X := X) n ⋙ ShortComplex.π₃ where
  app K := ((truncSES Λ (X := X) n).obj K).g
  naturality _ _ φ := ((truncSES Λ (X := X) n).map φ).comm₂₃

/-- The comparison `coker ⟶ τ≥(n+1) τ≥n K`. -/
def truncSESψ (n : ℤ) : truncSES.{u} Λ (X := X) n ⋙ ShortComplex.π₃ ⟶
    CochainComplex.Plus.truncGEFunctor (C := EtaleModules.{u, 0} Λ X) n ⋙
      CochainComplex.Plus.truncGEFunctor (n + 1) where
  app K := ObjectProperty.homMk ((K.obj.truncGE n).shortComplexTruncLEX₃ToTruncGE n (n + 1) rfl)
  naturality K K' u := by
    apply ObjectProperty.hom_ext
    refine (cancel_epi (cokernel.π (CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X)
        n |>.app K).hom)).1 ?_
    have e1 := congrArg (fun t => t.hom) (((truncSES Λ (X := X) n).map u).comm₂₃)
    have e3 := congrArg (fun t => t.hom)
      ((CochainComplex.Plus.πTruncGE (C := EtaleModules.{u, 0} Λ X) (n + 1)).naturality
        ((CochainComplex.Plus.truncGEFunctor n).map u))
    have e2 : ∀ K'' : CochainComplex.Plus (EtaleModules.{u, 0} Λ X),
        cokernel.π ((CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X) n).app K'').hom ≫
          (K''.obj.truncGE n).shortComplexTruncLEX₃ToTruncGE n (n + 1) rfl =
          (K''.obj.truncGE n).πTruncGE (n + 1) := fun K'' =>
      (K''.obj.truncGE n).g_shortComplexTruncLEX₃ToTruncGE n (n + 1) rfl
    dsimp at e1 e3 ⊢
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => t ≫ _) e1.symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => _ ≫ t) (e2 K')) ?_
    refine Eq.trans e3 ?_
    refine Eq.trans (congrArg (fun t => t ≫ _) (e2 K).symm) ?_
    exact Category.assoc _ _ _

lemma truncSESg_ψ (n : ℤ) : truncSESg Λ (X := X) n ≫ truncSESψ Λ n =
    CochainComplex.Plus.πTruncGEComp n (n + 1) :=
  NatTrans.ext (funext fun K => ObjectProperty.hom_ext _
    ((K.obj.truncGE n).g_shortComplexTruncLEX₃ToTruncGE n (n + 1) rfl))

omit [Fintype k] in
instance isIso_whiskerRight_truncSESψ (n i : ℤ) :
    IsIso (Functor.whiskerRight (truncSESψ.{u} Λ (X := X) n)
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i)) := by
  have : ∀ K, IsIso ((Functor.whiskerRight (truncSESψ.{u} Λ (X := X) n)
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i)).app K) := fun K => by
    have : QuasiIso ((truncSESψ Λ (X := X) n).app K).hom :=
      inferInstanceAs (QuasiIso ((K.obj.truncGE n).shortComplexTruncLEX₃ToTruncGE n (n + 1) rfl))
    have := isIso_compactSupportFrobeniusFunctor_map_of_quasiIso Λ f j kbar
      ((truncSESψ Λ (X := X) n).app K)
    change IsIso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map
      ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map _))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- `Hⁱ_c(X_k̄, coker) ≅ Hⁱ_c(X_k̄, τ_{≥ n+1} K)`. -/
def truncSESe (n i : ℤ) :
    truncSES.{u} Λ (X := X) n ⋙ ShortComplex.π₃ ⋙
      compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i ≅
      compactSupportTruncHomology Λ f j kbar (n + 1) i :=
  asIso (Functor.whiskerRight (truncSESψ.{u} Λ (X := X) n)
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i) ≫
    inv (Functor.whiskerRight (CochainComplex.Plus.truncGEπTruncGE n (n + 1))
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i)))

omit [Fintype k] in
lemma compactSupportTruncToTrunc_eq (n i : ℤ) :
    compactSupportTruncToTrunc Λ f j kbar n i =
      Functor.whiskerRight (truncSESg.{u} Λ (X := X) n)
        (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i) ≫
        (truncSESe Λ f j kbar n i).hom := by
  rw [compactSupportTruncToTrunc, ← truncSESg_ψ, Functor.whiskerRight_comp, Category.assoc]
  rfl

omit [Fintype k] in
open DirichletWeylBound.CharSum.TruncConnecting in
theorem exists_compactSupportTruncConnecting (n i : ℤ) :
    ∃ δ : compactSupportTruncHomology Λ f j kbar (n + 1) i ⟶
        compactSupportGradedHomology Λ f j kbar n (i + 1),
      ∀ K, Function.Exact ((compactSupportTruncToTrunc Λ f j kbar n i).app K).hom (δ.app K).hom ∧
        Function.Exact (δ.app K).hom ((compactSupportGradedToTrunc Λ f j kbar n (i + 1)).app
            K).hom := by
  let S := truncSES.{u} Λ (X := X) n
  have hS := fun K => cokSES_shortExact
    (CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X) n) K
  let δL := lesδ (compactSupportDerivedFunctor Λ f j kbar) S hS
    (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar)
    (compactSupportFrobeniusFunctorIso Λ f j kbar) i
  refine ⟨(truncSESe Λ f j kbar n i).inv ≫ δL, fun K => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := exists_exact_g_lesδ (compactSupportDerivedFunctor Λ f j kbar) S hS
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar)
      (compactSupportFrobeniusFunctorIso Λ f j kbar) i K
    let e' : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).obj
        ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).obj (S.obj K).X₃) ≅
        (compactSupportTruncHomology Λ f j kbar (n + 1) i).obj K :=
      (truncSESe Λ f j kbar n i).app K
    have hc : (compactSupportTruncToTrunc Λ f j kbar n i).app K =
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map
          ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map ((S.obj K).g)) ≫ e'.hom := by
      rw [compactSupportTruncToTrunc_eq]
      rfl
    have w2 : (compactSupportTruncToTrunc Λ f j kbar n i).app K ≫
        ((truncSESe Λ f j kbar n i).inv.app K ≫ δL.app K) = 0 := by
      calc _ = ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map
          ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map ((S.obj K).g)) ≫ e'.hom) ≫
            ((truncSESe Λ f j kbar n i).inv.app K ≫ δL.app K) :=
          congrArg (fun t => t ≫ _) hc
        _ = (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map
          ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map ((S.obj K).g)) ≫
            δL.app K := by
          refine (Category.assoc _ _ _).trans ?_
          refine congrArg (fun t => _ ≫ t) ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          refine Eq.trans (congrArg (fun t => t ≫ _) e'.hom_inv_id) ?_
          exact Category.id_comp _
        _ = 0 := w
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk _ _ w2)).1 ?_
    let Sc' : ShortComplex (ModuleCat.{u + 1} Λ) := ShortComplex.mk _ _ w
    have hw' : Sc'.Exact := hw
    refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (Iso.refl _) e'.symm (Iso.refl _)
      ?_ ?_ : ShortComplex.mk _ _ w2 ≅ Sc')).2 hw'
    · refine (Category.id_comp _).trans ?_
      refine Eq.trans ?_ (congrArg (fun t => t ≫ e'.inv) hc).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) e'.hom_inv_id).symm
      exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
  · obtain ⟨w, hw⟩ := exists_exact_δ_f (compactSupportDerivedFunctor Λ f j kbar) S hS
      (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar)
      (compactSupportFrobeniusFunctorIso Λ f j kbar) i K
    let e' : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).obj
        ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).obj (S.obj K).X₃) ≅
        (compactSupportTruncHomology Λ f j kbar (n + 1) i).obj K :=
      (truncSESe Λ f j kbar n i).app K
    have w2 : ((truncSESe Λ f j kbar n i).inv.app K ≫ δL.app K) ≫
        (compactSupportGradedToTrunc Λ f j kbar n (i + 1)).app K = 0 :=
      (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) w).trans (comp_zero))
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk _ _ w2)).1 ?_
    let Sc' : ShortComplex (ModuleCat.{u + 1} Λ) := ShortComplex.mk _ _ w
    have hw' : Sc'.Exact := hw
    refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk e'.symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ : ShortComplex.mk _ _ w2 ≅ Sc')).2 hw'
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
end Connecting

end Stacks.EtaleCohomology
