module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilPurity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilLift
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: the diagonal set-up

(D0) injectivity of `stalk w → stalk η` for an integral scheme.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- (D0) On an integral scheme, the specialization map from the stalk at `w` to the stalk at the
generic point is injective. -/
theorem stalkSpecializes_generic_injective (T : Scheme.{u}) [IsIntegral T] (w : T) :
    Function.Injective (T.presheaf.stalkSpecializes (genericPoint_specializes w)).hom := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨W, hw, s, rfl⟩ := T.presheaf.germ_exist (x := w) a
  have hη : genericPoint T ∈ W :=
    (genericPoint_spec T).mem_open_set_iff W.2 |>.mpr ⟨w, Set.mem_univ _, hw⟩
  rw [← CommRingCat.comp_apply, T.presheaf.germ_stalkSpecializes] at ha
  have : T.presheaf.germ W (genericPoint T) hη s = 0 := ha
  have := germ_injective_of_isIntegral T (genericPoint T) hη (this.trans (map_zero _).symm)
  rw [this, map_zero]

section Setup

open scoped MonObj

variable {L : Type u} [Field L] (X A : Over (Spec (.of L))) [GrpObj A]

/-- `P = X ×_L X`. -/
abbrev dP : Scheme.{u} := pullback X.hom X.hom

/-- The diagonal `δ : X ⟶ X ×_L X`. -/
def dδ : X.left ⟶ dP X := pullback.lift (𝟙 _) (𝟙 _) (by simp)

/-- The open `U ×_L U` of `X ×_L X`. -/
abbrev dN₀ (U : X.left.Opens) : (dP X).Opens :=
  (pullback.fst X.hom X.hom) ⁻¹ᵁ U ⊓ (pullback.snd X.hom X.hom) ⁻¹ᵁ U

theorem dN₀_le_fst (U : X.left.Opens) : dN₀ X U ≤ (pullback.fst X.hom X.hom) ⁻¹ᵁ U := inf_le_left

theorem dN₀_le_snd (U : X.left.Opens) : dN₀ X U ≤ (pullback.snd X.hom X.hom) ⁻¹ᵁ U := inf_le_right

/-- `N₀` as an object over `Spec L`. -/
abbrev dT₀ (U : X.left.Opens) : Over (Spec (.of L)) :=
  Over.mk ((dN₀ X U).ι ≫ pullback.fst X.hom X.hom ≫ X.hom)

variable {X A} {U : X.left.Opens} {f₀ : (U : Scheme.{u}) ⟶ A.left}
  (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

/-- `f₀ ∘ pr₁` on `U ×_L U`, as a morphism over `Spec L`. -/
def da₁ : dT₀ X U ⟶ A :=
  Over.homMk (((pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U)) ≫ f₀) (by
    simp only [Category.assoc, hf₀]
    rw [← Category.assoc ((pullback.fst X.hom X.hom).resLE _ _ _), Scheme.Hom.resLE_comp_ι]
    simp [dT₀])

/-- `f₀ ∘ pr₂` on `U ×_L U`, as a morphism over `Spec L`. -/
def da₂ : dT₀ X U ⟶ A :=
  Over.homMk (((pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U)) ≫ f₀) (by
    simp only [Category.assoc, hf₀]
    rw [← Category.assoc ((pullback.snd X.hom X.hom).resLE _ _ _), Scheme.Hom.resLE_comp_ι]
    simp [dT₀, pullback.condition])

/-- `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂` on `U ×_L U`, defined using the group structure on
`Hom_{Spec L}(T₀, A)`. -/
def dΦ₀ : (dN₀ X U : Scheme.{u}) ⟶ A.left := (da₁ hf₀ * (da₂ hf₀)⁻¹).left

@[reassoc (attr := simp)]
theorem dδ_fst : dδ X ≫ pullback.fst X.hom X.hom = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dδ_snd : dδ X ≫ pullback.snd X.hom X.hom = 𝟙 _ := pullback.lift_snd _ _ _

/-- `δ y ∈ N₀` for `y ∈ U`. -/
theorem dδ_mem {U : X.left.Opens} {y : X.left} (hy : y ∈ U) : dδ X y ∈ dN₀ X U := by
  refine ⟨?_, ?_⟩
  · show (dδ X ≫ pullback.fst X.hom X.hom) y ∈ U
    rw [dδ_fst]; exact hy
  · show (dδ X ≫ pullback.snd X.hom X.hom) y ∈ U
    rw [dδ_snd]; exact hy

theorem dU_le_dδ_preimage (U : X.left.Opens) : U ≤ (dδ X) ⁻¹ᵁ (dN₀ X U) := fun _ hy => dδ_mem hy

/-- The diagonal restricted to `U`, landing in `U ×_L U`. -/
def dδU (U : X.left.Opens) : (U : Scheme.{u}) ⟶ (dN₀ X U : Scheme.{u}) :=
  (dδ X).resLE (dN₀ X U) U (dU_le_dδ_preimage U)

@[reassoc (attr := simp)]
theorem dδU_ι (U : X.left.Opens) : dδU U ≫ (dN₀ X U).ι = U.ι ≫ dδ X :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem dδU_resLE_fst (U : X.left.Opens) :
    dδU U ≫ (pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U) = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, dδU_ι,
    Category.assoc, dδ_fst]
  simp

@[reassoc (attr := simp)]
theorem dδU_resLE_snd (U : X.left.Opens) :
    dδU U ≫ (pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U) = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, dδU_ι,
    Category.assoc, dδ_snd]
  simp

/-- (D1) `Φ₀ ∘ δ` is the constant map to the unit section on `U`. -/
theorem dδU_comp_dΦ₀ : dδU U ≫ dΦ₀ hf₀ = U.ι ≫ X.hom ≫ η[A].left := by
  let d : Over.mk (U.ι ≫ X.hom) ⟶ dT₀ X U :=
    Over.homMk (dδU U) (by
      simp [dT₀])
  let g : Over.mk (U.ι ≫ X.hom) ⟶ A := Over.homMk f₀ (by simpa using hf₀)
  have h1 : d ≫ da₁ hf₀ = g := by
    ext; simp [d, g, da₁, dδU_resLE_fst]
  have h2 : d ≫ da₂ hf₀ = g := by
    ext; simp [d, g, da₂, dδU_resLE_snd]
  have := congrArg CommaMorphism.left
    (show d ≫ (da₁ hf₀ * (da₂ hf₀)⁻¹) = 1 by
      rw [MonObj.comp_mul, GrpObj.comp_inv, h1, h2]; exact mul_inv_cancel _)
  rw [Hom.one_def] at this
  simpa [dΦ₀, d] using this

end Setup

end KLOS.AV

end
