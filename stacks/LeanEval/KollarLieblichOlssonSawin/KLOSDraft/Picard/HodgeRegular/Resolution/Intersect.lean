module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Hodge
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.Basic
public import StacksFrontier.AlgebraicGeometry.NormAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic

set_option maxSynthPendingDepth 3

/-!
# Node H1, step R2a: `intersect2` as a bilinear form on the Picard group

`intersect2 f hd L₁ L₂ = B([L₁],[L₂])` for the `ℤ`-bilinear form `B = picardIntersection` on
`Pic(Y)` (Stacks 0BER). This gives additivity, vanishing on the unit and on tensor powers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRes

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
  (hd : topologicalKrullDim Y ≤ 2)

/-- Symmetric-free additivity: `(L · A ⊗ B) = (L · A) + (L · B)`. -/
theorem intersect2_schemeTensor_right (L A B : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 B] :
    letI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
        (Stacks.SheafOfModules.schemeTensor Y A B) :=
      Stacks.SheafOfModules.isInvertible_schemeTensor Y A B inferInstance inferInstance
    intersect2 f hd L (Stacks.SheafOfModules.schemeTensor Y A B) =
      intersect2 f hd L A + intersect2 f hd L B := by
  letI hT : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Stacks.SheafOfModules.schemeTensor Y A B) :=
    Stacks.SheafOfModules.isInvertible_schemeTensor Y A B inferInstance inferInstance
  unfold intersect2
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L, Stacks.SheafOfModules.schemeTensor Y A B] j) := fun j => by fin_cases j <;> assumption
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L, A] j) := fun j => by fin_cases j <;> assumption
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L, B] j) := fun j => by fin_cases j <;> assumption
  exact intersectionNumber_tensor k f (𝟙 Y) 2 hd 1 _ _ _
    (fun q hq => by fin_cases q <;> simp_all) (fun q hq => by fin_cases q <;> simp_all)
    (Iso.refl _)

/-- `intersect2` only depends on the isomorphism classes of its arguments. -/
theorem intersect2_congr {L L' A A' : Y.Modules}
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L']
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A']
    (e₁ : L ≅ L') (e₂ : A ≅ A') : intersect2 f hd L A = intersect2 f hd L' A' := by
  unfold intersect2
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L, A] j) := fun j => by fin_cases j <;> assumption
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L', A'] j) := fun j => by fin_cases j <;> assumption
  exact intersectionNumber_eq_of_forall_iso k f (𝟙 Y) 2 hd _ _
    (fun q => by fin_cases q; exacts [⟨e₁⟩, ⟨e₂⟩])

section PicardClasses

open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass pullbackPicardHom_comp_apply)

/-- The Picard class of an invertible module. -/
abbrev pc (L : Y.Modules) [h : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    Y.picardGroup :=
  Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L h

/-- `intersect2` as the bilinear form `picardIntersection` on classes. -/
theorem intersect2_eq_form (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    intersect2 f hd L M = picardIntersection k f (𝟙 Y) 2 hd ![pc L, pc M] := by
  unfold intersect2
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (![L, M] j) := fun j => by fin_cases j <;> assumption
  rw [← picardIntersection_picardClass k f (𝟙 Y) 2 hd ![L, M]]
  congr 1
  funext q
  fin_cases q <;> rfl

/-- The second slot of `intersect2` as an additive map on `Pic(Y)`. -/
def slot2 (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    Y.picardGroup →+ ℤ :=
  AddMonoidHom.mk' (fun c => picardIntersection k f (𝟙 Y) 2 hd ![pc L, c]) (fun a b => by
    have e : ∀ c : Y.picardGroup, Function.update ![pc L, (0 : Y.picardGroup)] 1 c = ![pc L, c] := by
      intro c; ext i; fin_cases i <;> simp
    have := (picardIntersection k f (𝟙 Y) 2 hd).map_update_add ![pc L, 0] 1 a b
    rw [e, e, e] at this
    exact this)

theorem intersect2_eq_slot2 (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    intersect2 f hd L M = slot2 f hd L (pc M) :=
  intersect2_eq_form f hd L M

theorem pc_tensorPowModule (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (a : ℕ)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Ample.tensorPowModule Y M a)] :
    pc (Stacks.Ample.tensorPowModule Y M a) = a • pc M :=
  by
  have hn : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      (Stacks.SheafOfModules.Invertible.tensorPowerModule' (X := Y.toRingedSpace) M (a : ℤ)) :=
    inferInstance
  have h1 := Stacks.SheafOfModules.Invertible.picardClass_tensorPowerModule'
    (X := Y.toRingedSpace) M inferInstance a hn
  refine Eq.trans ?_ h1
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
    ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso Y M (a : ℤ)).symm⟩

theorem pc_pullback {X : Scheme.{u}} (π : Y ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    pc ((Scheme.Modules.pullback π).obj M) = pullbackPicardHom π (pc M) := by
  refine Eq.trans ?_ (pullbackPicardHom_picardClass π M inferInstance).symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
    ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso π).app M⟩

theorem intersect2_tensorPullbackPow {X : Scheme.{u}} (π : Y ⟶ X) (G : Y.Modules)
    (M : X.Modules) (a : ℕ) (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule π G M a)] :
    intersect2 f hd A (Stacks.AmplePullbackPart1.tensorPullbackPowModule π G M a) =
      intersect2 f hd A G + a * intersect2 f hd A ((Scheme.Modules.pullback π).obj M) := by
  rw [intersect2_eq_slot2, intersect2_eq_slot2, intersect2_eq_slot2]
  have hPow : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule X M a) := inferInstance
  have hP : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Stacks.AmpleLocallyClosed.pullbackModule π (Stacks.Ample.tensorPowModule X M a)) :=
    inferInstance
  have h1 : pc (Stacks.AmplePullbackPart1.tensorPullbackPowModule π G M a) =
      pc G + pc (Stacks.AmpleLocallyClosed.pullbackModule π (Stacks.Ample.tensorPowModule X M a)) :=
    Stacks.SheafOfModules.picardClass_schemeTensor Y G _ inferInstance hP
  have h2 : pc (Stacks.AmpleLocallyClosed.pullbackModule π (Stacks.Ample.tensorPowModule X M a))
      = a • pullbackPicardHom π (pc M) := by
    have h3 : pc (Stacks.AmpleLocallyClosed.pullbackModule π (Stacks.Ample.tensorPowModule X M a))
        = pullbackPicardHom π (pc (Stacks.Ample.tensorPowModule X M a)) :=
      (pullbackPicardHom_picardClass π _ hPow).symm
    rw [h3, pc_tensorPowModule M a, map_nsmul]
  rw [h1, h2, pc_pullback, map_add, map_nsmul]
  simp

theorem intersect2_congr_pc {A A' M M' : Y.Modules}
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A']
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M']
    (hA : pc A = pc A') (hM : pc M = pc M') : intersect2 f hd A M = intersect2 f hd A' M' := by
  rw [intersect2_eq_form, intersect2_eq_form, hA, hM]

theorem pc_pullback_comp {X Z : Scheme.{u}} (φ : Y ⟶ X) (ψ : X ⟶ Z) (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] :
    pc ((Scheme.Modules.pullback (φ ≫ ψ)).obj L) =
      pc ((Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj L)) := by
  rw [pc_pullback, pc_pullback, pc_pullback, pullbackPicardHom_comp_apply]

theorem pc_unit : pc (Stacks.Ample.unitModule Y) = 0 :=
  Stacks.SheafOfModules.picardClass_zero _ _

theorem intersect2_unit_right (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    intersect2 f hd L (Stacks.Ample.unitModule Y) = 0 := by
  rw [intersect2_eq_slot2, pc_unit, map_zero]

end PicardClasses

end KLOS.HodgeRes

end
