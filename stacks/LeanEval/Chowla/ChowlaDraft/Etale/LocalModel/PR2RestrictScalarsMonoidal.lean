module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.Algebra.Category.ModuleCat.Monoidal.LargeUniverse

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Restriction of scalars along a ring isomorphism is strong monoidal

For a ring isomorphism `e : R ≃+* S` with `R : Type (max w s)` and `S : Type s`, restriction of
scalars `ModuleCat.{max w s} S ⥤ ModuleCat.{max w s} R` is strong monoidal, where the source carries
the lifted monoidal structure `ModuleCat.liftedModuleMonoidal` and the target Mathlib's.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w s u₁ v₁ u₂ v₂ u₃ v₃


/-- Pin down Mathlib's monoidal structure on modules over a ring in the module universe. -/
@[instance_reducible] def instMonoidalModuleCatSelf {R : Type (max w s)} [CommRing R] :
    MonoidalCategory (ModuleCat.{max w s} R) := ModuleCat.monoidalCategory

/-- The lifted monoidal structure on modules over a ring in a smaller universe. -/
@[instance_reducible] def instMonoidalModuleCatLifted {S : Type s} [CommRing S] :
    MonoidalCategory (ModuleCat.{max w s} S) := ModuleCat.liftedModuleMonoidal.{s, w}

namespace ChowlaDraft
namespace PR2

variable {R : Type (max w s)} {S : Type s} [CommRing R] [CommRing S] (e : R ≃+* S)

/-- Restriction of scalars along `e`, in the module universe `max w s`. -/
abbrev restrictFun : ModuleCat.{max w s} S ⥤ ModuleCat.{max w s} R :=
  ModuleCat.restrictScalars.{max w s} e.toRingHom

/-- The bilinear map `Φ M × Φ N → Φ (M ⊗_S N)`. -/
def restrictTensorBil (M N : ModuleCat.{max w s} S) :
    (restrictFun e).obj M →ₗ[R] (restrictFun e).obj N →ₗ[R] (restrictFun e).obj (ModuleCat.of S (M ⊗[S] N)) :=
  LinearMap.mk₂ R
    (fun (x : (restrictFun e).obj M) (y : (restrictFun e).obj N) =>
      ((show M from x) ⊗ₜ[S] (show N from y) : M ⊗[S] N))
    (fun x x' y => TensorProduct.add_tmul _ _ _)
    (fun r x y => by
      change ((e r • (show M from x)) ⊗ₜ[S] (show N from y) : M ⊗[S] N) =
        e r • ((show M from x) ⊗ₜ[S] (show N from y) : M ⊗[S] N)
      exact TensorProduct.smul_tmul' (e r) _ _)
    (fun x y y' => TensorProduct.tmul_add _ _ _)
    (fun r x y => by
      change ((show M from x) ⊗ₜ[S] (e r • (show N from y)) : M ⊗[S] N) =
        e r • ((show M from x) ⊗ₜ[S] (show N from y) : M ⊗[S] N)
      exact (TensorProduct.tmul_smul (e r) _ _).trans (TensorProduct.smul_tmul' _ _ _).symm
        |>.symm.symm)

/-- The comparison `Φ M ⊗_R Φ N ⟶ Φ (M ⊗_S N)`. -/
def restrictTensorHom (M N : ModuleCat.{max w s} S) :
    (restrictFun e).obj M ⊗ (restrictFun e).obj N ⟶ (restrictFun e).obj (ModuleCat.of S (M ⊗[S] N)) :=
  ModuleCat.ofHom (Y := (restrictFun e).obj (ModuleCat.of S (M ⊗[S] N))) (TensorProduct.lift (restrictTensorBil e M N))

@[simp] lemma restrictTensorHom_tmul (M N : ModuleCat.{max w s} S) (x : M) (y : N) :
    (restrictTensorHom e M N).hom
      ((show (restrictFun e).obj M from x) ⊗ₜ[R] (show (restrictFun e).obj N from y)) =
      (x ⊗ₜ[S] y : M ⊗[S] N) := rfl

/-- The comparison map `Φ M ⊗_R Φ N ⟶ Φ (M ⊗_S N)` is bijective. -/
theorem bijective_restrictTensorHom (M N : ModuleCat.{max w s} S) :
    Function.Bijective (restrictTensorHom e M N).hom := by
  let toM : M → (restrictFun e).obj M := id
  let toN : N → (restrictFun e).obj N := id
  have hbal : ∀ (s : S) (m : M) (n : N), toM (s • m) ⊗ₜ[R] toN n = toM m ⊗ₜ[R] toN (s • n) := by
    intro s m n
    obtain ⟨r, rfl⟩ := e.surjective s
    exact TensorProduct.smul_tmul (R := R) r (toM m) (toN n)
  let g : (restrictFun e).obj (ModuleCat.of S (M ⊗[S] N)) →+
      (restrictFun e).obj M ⊗[R] (restrictFun e).obj N :=
    TensorProduct.liftAddHom
      { toFun := fun m =>
          { toFun := fun n => toM m ⊗ₜ[R] toN n
            map_zero' := TensorProduct.tmul_zero _ _
            map_add' := fun _ _ => TensorProduct.tmul_add _ _ _ }
        map_zero' := AddMonoidHom.ext fun _ => TensorProduct.zero_tmul _ _
        map_add' := fun _ _ => AddMonoidHom.ext fun _ => TensorProduct.add_tmul _ _ _ }
      hbal
  have h1 : ∀ t, g ((restrictTensorHom e M N).hom t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul m n => exact (TensorProduct.liftAddHom_tmul _ _ _ _)
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have h2 : Function.Surjective (restrictTensorHom e M N).hom := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m n => exact ⟨toM m ⊗ₜ[R] toN n, rfl⟩
    | add a b ha hb =>
      obtain ⟨⟨a', rfl⟩, b', rfl⟩ := And.intro ha hb
      exact ⟨a' + b', map_add _ a' b'⟩
  exact ⟨Function.LeftInverse.injective h1, h2⟩

/-- The comparison map `restrictTensorHom` between the tensor product of restricted modules and the restriction of the tensor product is an isomorphism along a ring equivalence. -/
instance isIso_restrictTensorHom (M N : ModuleCat.{max w s} S) :
    IsIso (restrictTensorHom e M N) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_restrictTensorHom e M N)

/-- The comparison isomorphism `Φ M ⊗_R Φ N ≅ Φ (M ⊗_S N)`. -/
def restrictTensorIso (M N : ModuleCat.{max w s} S) :
    (restrictFun e).obj M ⊗ (restrictFun e).obj N ≅ (restrictFun e).obj (ModuleCat.of S (M ⊗[S] N)) :=
  asIso (restrictTensorHom e M N)

/-- The unit comparison `R ⟶ Φ (ULift S)`. -/
def restrictUnitHom : ModuleCat.of R R ⟶ (restrictFun e).obj (ModuleCat.of S (ULift.{w} S)) :=
  ModuleCat.ofHom (Y := (restrictFun e).obj (ModuleCat.of S (ULift.{w} S)))
    { toFun := fun r => ULift.up (e r)
      map_add' := fun a b => by simp; rfl
      map_smul' := fun a b => by
        change ULift.up (e (a * b)) = e a • ULift.up (e b)
        ext; simp }

/-- The unit comparison map `restrictUnitHom` is an isomorphism along a ring equivalence. -/
instance isIso_restrictUnitHom : IsIso (restrictUnitHom.{w, s} e) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b h => e.injective (congrArg ULift.down h), fun x => ?_⟩
  exact ⟨e.symm x.down, by apply ULift.ext; change e (e.symm x.down) = x.down; simp⟩

/-- Restriction of scalars along a ring isomorphism is strong monoidal (lifted structure on the
source, Mathlib's on the target). -/
def restrictCoreMonoidal :
    @Functor.CoreMonoidal _ _ (instMonoidalModuleCatLifted.{w, s} (S := S)) _ _
      (instMonoidalModuleCatSelf.{w, s} (R := R)) (restrictFun.{w, s} e) :=
  @Functor.CoreMonoidal.mk _ _ (instMonoidalModuleCatLifted.{w, s} (S := S)) _ _
    (instMonoidalModuleCatSelf.{w, s} (R := R)) (restrictFun.{w, s} e)
    (asIso (restrictUnitHom.{w, s} e)) (restrictTensorIso e)
    (fun f X' => by
      ext : 1
      exact TensorProduct.ext' fun x y => rfl)
    (fun X' f => by
      ext : 1
      exact TensorProduct.ext' fun x y => rfl)
    (fun X Y Z => by
      ext : 1
      exact TensorProduct.ext_threefold fun x y z => rfl)
    (fun X => by
      ext : 1
      exact TensorProduct.ext' fun x y => rfl)
    (fun X => by
      ext : 1
      exact TensorProduct.ext' fun x y => rfl)

section Generic

open GrothendieckTopology

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
  [HasWeakSheafify J A] [HasWeakSheafify J B] (Φ : A ⥤ B) [J.HasSheafCompose Φ]

/-- Composing with `Φ` and sheafifying is isomorphic to `sheafCompose J Φ`. -/
def composeAndSheafifyIso : Sheaf.composeAndSheafify J Φ ≅ sheafCompose J Φ :=
  Functor.isoWhiskerLeft (sheafCompose J Φ) (asIso (sheafificationAdjunction J B).counit)

/-- Post-composition with `Φ` on sheaves is a localization lifting of the presheaf-level whiskering composed with sheafification. -/
noncomputable instance lifting_sheafCompose [J.PreservesSheafification Φ] :
    Localization.Lifting (presheafToSheaf J A) J.W
      ((Functor.whiskeringRight Cᵒᵖ A B).obj Φ ⋙ presheafToSheaf J B) (sheafCompose J Φ) :=
  ⟨Functor.isoWhiskerLeft (presheafToSheaf J A) (composeAndSheafifyIso J Φ).symm ≪≫
    presheafToSheafCompComposeAndSheafifyIso J Φ⟩

section GenericMonoidal

variable [MonoidalCategory A] [MonoidalCategory B]
  [(J.W (A := A)).IsMonoidal] [(J.W (A := B)).IsMonoidal] [Φ.Monoidal]
  [J.PreservesSheafification Φ]

attribute [local instance] Sheaf.monoidalCategory in
/-- `sheafCompose J Φ` is monoidal when `Φ` is monoidal and preserves sheafification. -/
@[instance_reducible] noncomputable def sheafComposeMonoidal : (sheafCompose J Φ).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (presheafToSheaf J A) J.W (sheafCompose J Φ)
    ((Functor.whiskeringRight Cᵒᵖ A B).obj Φ ⋙ presheafToSheaf J B)

attribute [local instance] Sheaf.monoidalCategory in
/-- If `Φ` is monoidal and preserves sheafification, then `sheafCompose J Φ` commutes with
`- ⊗ N`. -/
theorem nonempty_sheafCompose_tensorRight_iso (N : Sheaf J A) :
    Nonempty (tensorRight N ⋙ sheafCompose J Φ ≅
      sheafCompose J Φ ⋙ tensorRight ((sheafCompose J Φ).obj N)) :=
  letI := sheafComposeMonoidal J Φ
  ⟨NatIso.ofComponents (fun M => (Functor.Monoidal.μIso (sheafCompose J Φ) M N).symm)
    (fun {M M'} f => by
      simp [Functor.LaxMonoidal.μ_natural_left])⟩

end GenericMonoidal

section Reflect

variable (Ψ : B ⥤ A) [Ψ.Full] [Ψ.Faithful] [J.HasSheafCompose Ψ]

omit [HasWeakSheafify J A] [HasWeakSheafify J B] in
/-- If `whiskerRight f Ψ` is inverted by sheafification for a fully faithful `Ψ` preserving
sheaves, so is `f`. -/
theorem W_of_W_whiskerRight {P Q : Cᵒᵖ ⥤ B} (f : P ⟶ Q) (hf : J.W (Functor.whiskerRight f Ψ)) :
    J.W f := by
  intro T hT
  have h := hf (T ⋙ Ψ) (HasSheafCompose.isSheaf T hT)
  have hP : Function.Bijective (fun g : P ⟶ T => Functor.whiskerRight g Ψ) :=
    ((Functor.FullyFaithful.ofFullyFaithful Ψ).whiskeringRight Cᵒᵖ).map_bijective P T
  have hQ : Function.Bijective (fun g : Q ⟶ T => Functor.whiskerRight g Ψ) :=
    ((Functor.FullyFaithful.ofFullyFaithful Ψ).whiskeringRight Cᵒᵖ).map_bijective Q T
  have : (fun g : P ⟶ T => Functor.whiskerRight g Ψ) ∘ (fun g : Q ⟶ T => f ≫ g) =
      (fun g : Q ⋙ Ψ ⟶ T ⋙ Ψ => Functor.whiskerRight f Ψ ≫ g) ∘
        (fun g : Q ⟶ T => Functor.whiskerRight g Ψ) := by
    funext g
    simp
  exact (Function.Bijective.of_comp_iff' hP _).1 (this ▸ h.comp hQ)

end Reflect

omit [HasWeakSheafify J A] [HasWeakSheafify J B] in
/-- The class `J.W` of morphisms inverted by sheafification is monoidal on `B` as soon as it is on
`A`, given a monoidal fully faithful functor `Ψ : B ⥤ A` preserving sheaves and sheafification. -/
theorem isMonoidal_W_of_monoidal_fullyFaithful [MonoidalCategory A] [MonoidalCategory B]
    [(J.W (A := A)).IsMonoidal] (Ψ : B ⥤ A) [Ψ.Monoidal] [Ψ.Full] [Ψ.Faithful]
    [J.HasSheafCompose Ψ] [J.PreservesSheafification Ψ] [(J.W (A := B)).IsMultiplicative] :
    (J.W (A := B)).IsMonoidal where
  whiskerLeft F {G₁ G₂} g hg := by
    refine W_of_W_whiskerRight J Ψ _ ?_
    let Ψ' := (Functor.whiskeringRight Cᵒᵖ B A).obj Ψ
    have h1 : J.W (Ψ'.obj F ◁ Ψ'.map g) :=
      (J.W (A := A)).whiskerLeft_mem _ _ (J.W_of_preservesSheafification Ψ g hg)
    exact ((J.W (A := A)).arrow_mk_iso_iff
      (Arrow.isoMk (Functor.Monoidal.μIso Ψ' F G₁) (Functor.Monoidal.μIso Ψ' F G₂)
        (Functor.LaxMonoidal.μ_natural_right Ψ' F g).symm :
        Arrow.mk (Ψ'.obj F ◁ Ψ'.map g) ≅ Arrow.mk (Ψ'.map (F ◁ g)))).1 h1
  whiskerRight {F₁ F₂} f hf G := by
    refine W_of_W_whiskerRight J Ψ _ ?_
    let Ψ' := (Functor.whiskeringRight Cᵒᵖ B A).obj Ψ
    have h1 : J.W (Ψ'.map f ▷ Ψ'.obj G) :=
      (J.W (A := A)).whiskerRight_mem _ (J.W_of_preservesSheafification Ψ f hf) _
    exact ((J.W (A := A)).arrow_mk_iso_iff
      (Arrow.isoMk (Functor.Monoidal.μIso Ψ' F₁ G) (Functor.Monoidal.μIso Ψ' F₂ G)
        (Functor.LaxMonoidal.μ_natural_left Ψ' f G).symm :
        Arrow.mk (Ψ'.map f ▷ Ψ'.obj G) ≅ Arrow.mk (Ψ'.map (f ▷ G)))).1 h1


end Generic


section RestrictScalars

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {R : Type (max w s)} {S : Type s} [CommRing R] [CommRing S] (e : R ≃+* S)

/-- Restriction of scalars along a ring equivalence `e` can be applied to sheaves (`HasSheafCompose`). -/
instance hasSheafCompose_restrictFun : J.HasSheafCompose (restrictFun.{w, s} e) := inferInstance

/-- Restriction of scalars along `e.symm` can be applied to sheaves (`HasSheafCompose`). -/
instance hasSheafCompose_restrictScalars_symm :
    J.HasSheafCompose (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom) := inferInstance

/-- Restriction of scalars along a ring equivalence preserves sheafification (it is an equivalence, hence part of an adjunction). -/
instance preservesSheafification_restrictFun :
    J.PreservesSheafification (restrictFun.{w, s} e) :=
  Sheaf.preservesSheafification_of_adjunction J
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).toAdjunction

/-- Restriction of scalars along `e.symm` preserves sheafification. -/
instance preservesSheafification_restrictScalars_symm :
    J.PreservesSheafification (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom) :=
  Sheaf.preservesSheafification_of_adjunction J
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction

/-- Restriction of scalars along a ring isomorphism as a monoidal functor. -/
noncomputable def restrictFunMonoidal :
    @Functor.Monoidal _ _ (instMonoidalModuleCatLifted.{w, s} (S := S)) _ _
      (instMonoidalModuleCatSelf.{w, s} (R := R)) (restrictFun.{w, s} e) :=
  @Functor.CoreMonoidal.toMonoidal _ _ (instMonoidalModuleCatLifted.{w, s} (S := S)) _ _
    (instMonoidalModuleCatSelf.{w, s} (R := R)) _ (restrictCoreMonoidal e)

end RestrictScalars

end PR2
end ChowlaDraft
