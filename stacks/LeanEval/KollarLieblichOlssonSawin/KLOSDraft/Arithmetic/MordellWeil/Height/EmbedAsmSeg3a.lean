module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence

set_option maxSynthPendingDepth 3

/-!
# External product of global sections

Defines the external product `boxS` of global sections of two modules and proves its
compatibility with pullback (`comparison_boxS`, `pgs_eq_pullbackUnit`), together with the
trivialization data `extTriv` used when comparing pulled-back line bundles on `A ×_k A`.
Part of the Segre step in the height embedding (`EmbedAsmSeg*`).

## Main results
* `KLOS.MordellWeil.Height.Asm.boxS` : the external product of two global sections.
* `KLOS.MordellWeil.Height.Asm.comparison_boxS` : the pullback tensor comparison sends the
  pullback of `boxS a b` to the tensor of the pullbacks of `a` and `b`.
* `KLOS.MordellWeil.Height.Asm.extTriv` : trivialization of the pullback along a section,
  with `extTriv_hom` computing it.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample TopologicalSpace

namespace KLOS.MordellWeil.Height.Asm

universe u

open Stacks.RingedSpace Stacks.PullbackTensorCoherence RingedSpaceModuleAdjunction
attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory
  Stacks.AlgebraicGeometry.ThetaMul.schemeMonoidal

/-- The external product of two global sections. -/
def boxS {Z : Scheme.{u}} (A B : Z.Modules) (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    Γ(Stacks.SheafOfModules.schemeTensor Z A B, ⊤) :=
  tmul Z.toRingedSpace A B (op ⊤) a b

theorem comparison_boxS {W Z : Scheme.{u}} (f : W ⟶ Z) (A B : Z.Modules) (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    (pullbackTensorComparison f.toLRSHom.toShHom A B).val.app (op ⊤)
      (pullbackUnit f.toLRSHom.toShHom (A ⊗ B) (op ⊤) (boxS A B a b)) =
    tmul W.toRingedSpace _ _ (op ⊤) (pullbackUnit f.toLRSHom.toShHom A (op ⊤) a)
      (pullbackUnit f.toLRSHom.toShHom B (op ⊤) b) :=
  pullbackTensorComparison_pullbackUnit f.toLRSHom.toShHom A B (op ⊤) a b


theorem pgs_eq_pullbackUnit {W Z : Scheme.{u}} (f : W ⟶ Z) (A : Z.Modules) (a : Γ(A, ⊤)) :
    pullbackGlobalSections f A a = pullbackUnit f.toLRSHom.toShHom A (op ⊤) a :=
  AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit f A a

section ExtCore

variable {T P X : Scheme.{u}} (z : T ⟶ P) (p₁ p₂ : P ⟶ X) (M M' : X.Modules)

/-- The trivialisation of the pullback of an external product. -/
def extTriv (φ : (Scheme.Modules.pullback (z ≫ p₁)).obj M ≅ unitModule T)
    (ψ : (Scheme.Modules.pullback (z ≫ p₂)).obj M' ≅ unitModule T) :
    (Scheme.Modules.pullback z).obj
      (Stacks.SheafOfModules.schemeTensor P ((Scheme.Modules.pullback p₁).obj M)
        ((Scheme.Modules.pullback p₂).obj M')) ≅ unitModule T :=
  @asIso _ _ _ _ (pullbackTensorComparison z.toLRSHom.toShHom _ _)
    (isIso_pullbackTensorComparison _ _ _) ≪≫
    tensorIso ((Scheme.Modules.pullbackComp z p₁).app M ≪≫ φ)
      ((Scheme.Modules.pullbackComp z p₂).app M' ≪≫ ψ) ≪≫ λ_ (𝟙_ T.Modules)

theorem extTriv_hom (φ : (Scheme.Modules.pullback (z ≫ p₁)).obj M ≅ unitModule T)
    (ψ : (Scheme.Modules.pullback (z ≫ p₂)).obj M' ≅ unitModule T) :
    (extTriv z p₁ p₂ M M' φ ψ).hom =
      pullbackTensorComparison z.toLRSHom.toShHom _ _ ≫
      (((Scheme.Modules.pullbackComp z p₁).app M ≪≫ φ).hom ⊗ₘ
        ((Scheme.Modules.pullbackComp z p₂).app M' ≪≫ ψ).hom) ≫ (λ_ (𝟙_ T.Modules)).hom := by
  rfl

theorem seg3_app_comp {Y : Scheme.{u}} {M N Q : Y.Modules} (A : M ⟶ N) (B : N ⟶ Q) (x : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (A ≫ B) ⊤ x = Scheme.Modules.Hom.app B ⊤ (Scheme.Modules.Hom.app A ⊤ x) :=
  rfl

/-- Global sections of the unit module are global functions. -/
abbrev seg3Ring' {T : Scheme.{u}} (x : Γ(𝟙_ T.Modules, ⊤)) : Γ(T, ⊤) := x

/-- Global sections of `unitModule T` are global functions on `T`. -/
abbrev seg3Ring {T : Scheme.{u}} (x : Γ(unitModule T, ⊤)) : Γ(T, ⊤) := x

theorem tensorHom_tmul_scheme {T : Scheme.{u}} {A B A' B' : T.Modules} (u : A ⟶ A') (v : B ⟶ B')
    (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    Scheme.Modules.Hom.app (u ⊗ₘ v) ⊤ (tmul T.toRingedSpace A B (op ⊤) a b) =
      tmul T.toRingedSpace A' B' (op ⊤) (Scheme.Modules.Hom.app u ⊤ a)
        (Scheme.Modules.Hom.app v ⊤ b) :=
  tensorHom_tmul u v (op ⊤) a b

theorem leftUnitor_tmul_scheme {T : Scheme.{u}} (r b : Γ(𝟙_ T.Modules, ⊤)) :
    seg3Ring' (Scheme.Modules.Hom.app (λ_ (𝟙_ T.Modules)).hom ⊤
      (tmul T.toRingedSpace (𝟙_ T.Modules) (𝟙_ T.Modules) (op ⊤) r b)) = seg3Ring' r * seg3Ring' b :=
  leftUnitor_hom_tmul (Z := T.toRingedSpace) (op ⊤) r b


theorem extTriv_eval (φ : (Scheme.Modules.pullback (z ≫ p₁)).obj M ≅ unitModule T)
    (ψ : (Scheme.Modules.pullback (z ≫ p₂)).obj M' ≅ unitModule T)
    (s : Γ(M, ⊤)) (t : Γ(M', ⊤)) :
    seg3Ring (Scheme.Modules.Hom.app (extTriv z p₁ p₂ M M' φ ψ).hom ⊤
      (pullbackGlobalSections z _ (boxS _ _ (pullbackGlobalSections p₁ M s)
        (pullbackGlobalSections p₂ M' t)))) =
    seg3Ring (Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections (z ≫ p₁) M s)) *
    seg3Ring (Scheme.Modules.Hom.app ψ.hom ⊤ (pullbackGlobalSections (z ≫ p₂) M' t)) := by
  have h1 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp z p₁ M s
  have h2 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp z p₂ M' t
  have h3 := comparison_boxS z _ _ (pullbackGlobalSections p₁ M s) (pullbackGlobalSections p₂ M' t)
  have hA : (Scheme.Modules.Hom.app (pullbackTensorComparison z.toLRSHom.toShHom
        ((Scheme.Modules.pullback p₁).obj M) ((Scheme.Modules.pullback p₂).obj M')) ⊤
      (pullbackGlobalSections z _ (boxS _ _ (pullbackGlobalSections p₁ M s)
        (pullbackGlobalSections p₂ M' t)))) =
      tmul T.toRingedSpace _ _ (op ⊤) (pullbackGlobalSections z _ (pullbackGlobalSections p₁ M s))
        (pullbackGlobalSections z _ (pullbackGlobalSections p₂ M' t)) := by
    refine (congrArg (fun x => Scheme.Modules.Hom.app (pullbackTensorComparison z.toLRSHom.toShHom
        ((Scheme.Modules.pullback p₁).obj M) ((Scheme.Modules.pullback p₂).obj M')) ⊤ x)
      (pgs_eq_pullbackUnit z _ _)).trans (h3.trans ?_)
    exact congrArg₂ (tmul T.toRingedSpace _ _ (op ⊤)) (pgs_eq_pullbackUnit z _ _).symm
      (pgs_eq_pullbackUnit z _ _).symm
  have hB : Scheme.Modules.Hom.app (extTriv z p₁ p₂ M M' φ ψ).hom ⊤
      (pullbackGlobalSections z _ (boxS _ _ (pullbackGlobalSections p₁ M s)
        (pullbackGlobalSections p₂ M' t))) =
      Scheme.Modules.Hom.app (λ_ (𝟙_ T.Modules)).hom ⊤
        (tmul T.toRingedSpace (𝟙_ T.Modules) (𝟙_ T.Modules) (op ⊤)
          (Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections (z ≫ p₁) M s))
          (Scheme.Modules.Hom.app ψ.hom ⊤ (pullbackGlobalSections (z ≫ p₂) M' t))) := by
    rw [extTriv_hom]
    refine (seg3_app_comp _ _ _).trans ?_
    refine ((seg3_app_comp _ _ _).trans ?_)
    refine congrArg (Scheme.Modules.Hom.app (λ_ (𝟙_ T.Modules)).hom ⊤) ?_
    refine (congrArg (Scheme.Modules.Hom.app
      (((Scheme.Modules.pullbackComp z p₁).app M ≪≫ φ).hom ⊗ₘ
        ((Scheme.Modules.pullbackComp z p₂).app M' ≪≫ ψ).hom) ⊤) hA).trans ?_
    refine (tensorHom_tmul_scheme _ _ _ _).trans ?_
    exact congrArg₂ (tmul T.toRingedSpace _ _ (op ⊤))
      (congrArg (Scheme.Modules.Hom.app φ.hom ⊤) h1)
      (congrArg (Scheme.Modules.Hom.app ψ.hom ⊤) h2)
  exact (congrArg seg3Ring hB).trans (leftUnitor_tmul_scheme _ _)

end ExtCore

section ExtCoord

variable {L : Type u} [Field L] {P X : Scheme.{u}} (z : SpecL L ⟶ P) (p₁ p₂ : P ⟶ X)
  (M M' : X.Modules)

theorem coordAt_extTriv (φ : (Scheme.Modules.pullback (z ≫ p₁)).obj M ≅ unitModule (SpecL L))
    (ψ : (Scheme.Modules.pullback (z ≫ p₂)).obj M' ≅ unitModule (SpecL L))
    (s : Γ(M, ⊤)) (t : Γ(M', ⊤)) :
    coordAt z _ (extTriv z p₁ p₂ M M' φ ψ)
      (boxS _ _ (pullbackGlobalSections p₁ M s) (pullbackGlobalSections p₂ M' t)) =
    coordAt (z ≫ p₁) M φ s * coordAt (z ≫ p₂) M' ψ t := by
  have h := extTriv_eval z p₁ p₂ M M' φ ψ s t
  unfold coordAt
  exact (congrArg (ιG L).symm h).trans ((ιG L).symm.map_mul _ _)


/-- Coordinates of an external product of families of sections at a rational point. -/
theorem boxS_mem_coordSet {ι ι' : Type*} (σ : ι → Γ(M, ⊤)) (τ : ι' → Γ(M', ⊤))
    {v : ι → L} {w : ι' → L} (hv : v ∈ CoordSet (z ≫ p₁) M σ) (hw : w ∈ CoordSet (z ≫ p₂) M' τ) :
    (fun q : ι × ι' => v q.1 * w q.2) ∈ CoordSet z
      (Stacks.SheafOfModules.schemeTensor P ((Scheme.Modules.pullback p₁).obj M)
        ((Scheme.Modules.pullback p₂).obj M'))
      (fun q => boxS _ _ (pullbackGlobalSections p₁ M (σ q.1))
        (pullbackGlobalSections p₂ M' (τ q.2))) := by
  obtain ⟨φ, rfl⟩ := hv
  obtain ⟨ψ, rfl⟩ := hw
  exact ⟨extTriv z p₁ p₂ M M' φ ψ, funext fun q => (coordAt_extTriv z p₁ p₂ M M' φ ψ _ _).symm⟩

end ExtCoord

section Transport

variable {L : Type u} [Field L] {Y : Scheme.{u}} (z : SpecL L ⟶ Y) {N N' : Y.Modules}

/-- Coordinates are invariant under transport along an isomorphism of modules. -/
theorem coordSet_of_iso (e : N ≅ N') {ι : Type*} (σ : ι → Γ(N', ⊤)) {v : ι → L}
    (hv : v ∈ CoordSet z N' σ) :
    v ∈ CoordSet z N (fun i => Scheme.Modules.Hom.app e.inv ⊤ (σ i)) := by
  obtain ⟨φ', rfl⟩ := hv
  refine ⟨(Scheme.Modules.pullback z).mapIso e ≪≫ φ', funext fun i => ?_⟩
  unfold coordAt
  have h2 := Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app z e.hom
  have e1 : ∀ t : Γ(N, ⊤), pullbackGlobalSections z N' (Scheme.Modules.Hom.app e.hom ⊤ t) =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback z).map e.hom) ⊤
        (pullbackGlobalSections z N t) := fun t =>
    (ConcreteCategory.congr_hom h2 t).symm
  have e2 := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e (σ i)
  rw [← e2, e1]
  rfl

end Transport

end KLOS.MordellWeil.Height.Asm
end
