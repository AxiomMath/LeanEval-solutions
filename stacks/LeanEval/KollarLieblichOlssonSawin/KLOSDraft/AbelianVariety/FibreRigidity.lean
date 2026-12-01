module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FibreComp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Rigidity

set_option maxSynthPendingDepth 3

/-!
# Rigidity for homomorphisms `B_U ⟶ 𝒥` vanishing on a rational fibre
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

namespace KLOS.AV

variable {k : Type u} [Field k] {U : Over (Spec (.of k))} (u₀ : Spec (.of k) ⟶ U.left)
  (hu : u₀ ≫ U.hom = 𝟙 _)

/-- Evaluation at the rational point `u₀` of a hom `F B ⟶ 𝒥`. -/
def fibreHom {B : Over (Spec (.of k))} [GrpObj B] {𝒥 : Over U.left} [GrpObj 𝒥]
    (σ : (Over.pullback U.hom).obj B ⟶ 𝒥) :
    B ⟶ (Over.pullback u₀).obj 𝒥 :=
  inv (fibreComp U.hom u₀ hu B) ≫ (Over.pullback u₀).map σ

theorem fibreComp_naturality {B B' : Over (Spec (.of k))} [GrpObj B] [GrpObj B'] (ε : B ⟶ B') :
    (Over.pullback u₀).map ((Over.pullback U.hom).map ε) ≫ fibreComp U.hom u₀ hu B' =
      fibreComp U.hom u₀ hu B ≫ ε := by
  apply Over.OverMorphism.ext
  change ((Over.pullback u₀).map ((Over.pullback U.hom).map ε)).left ≫
      (pullback.fst ((Over.pullback U.hom).obj B').hom u₀ ≫ pullback.fst B'.hom U.hom) =
    (pullback.fst ((Over.pullback U.hom).obj B).hom u₀ ≫ pullback.fst B.hom U.hom) ≫ ε.left
  rw [← Category.assoc, pullbackMap_left_fst, Category.assoc, pullbackMap_left_fst,
    Category.assoc]

theorem unit_pullback_left_snd {S X : Scheme.{u}} (f : X ⟶ S) (B : Over S) [GrpObj B] :
    (η[(Over.pullback f).obj B] : 𝟙_ (Over X) ⟶ (Over.pullback f).obj B).left ≫
      pullback.snd B.hom f = 𝟙 X :=
  Over.w (η[(Over.pullback f).obj B])

theorem unit_pullback_left_fst {S X : Scheme.{u}} (f : X ⟶ S) (B : Over S) [GrpObj B] :
    (η[(Over.pullback f).obj B] : 𝟙_ (Over X) ⟶ (Over.pullback f).obj B).left ≫
      pullback.fst B.hom f = f ≫ η[B].left := by
  have h : (η[(Over.pullback f).obj B] : 𝟙_ (Over X) ⟶ (Over.pullback f).obj B) =
      Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[B] := rfl
  rw [h, Over.comp_left, Category.assoc]
  change _ ≫ ((Over.pullback f).map η[B]).left ≫ pullback.fst B.hom f = _
  rw [pullbackMap_left_fst, Over.ε_pullback_left]
  have e1 : pullback.fst (𝟙 S) f = pullback.snd (𝟙 S) f ≫ f := by
    simpa using pullback.condition (f := 𝟙 S) (g := f)
  have e2 : inv (pullback.snd (𝟙 S) f) ≫ pullback.fst (𝟙 S) f = f := by
    rw [IsIso.inv_comp_eq]; exact e1
  exact congrArg (· ≫ η[B].left) e2

variable {B : Over (Spec (.of k))} [GrpObj B] {𝒥 : Over U.left} [GrpObj 𝒥]

/-- The rigidity lemma for homomorphisms `B ×ₖ U ⟶ 𝒥` vanishing on the fibre over a rational
point. -/
theorem eq_one_of_fibreHom_eq_one [IsProper B.hom] [GeometricallyIntegral B.hom]
    [GeometricallyIntegral U.hom] [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
    [IsSeparated 𝒥.hom] (D : (Over.pullback U.hom).obj B ⟶ 𝒥) [IsMonHom D]
    (h : fibreHom u₀ hu D = 1) : D = 1 := by
  let Z : Over (Spec (.of k)) := (Over.map U.hom).obj 𝒥
  haveI : IsSeparated Z.hom := inferInstanceAs (IsSeparated (𝒥.hom ≫ U.hom))
  let y₀ : 𝟙_ (Over (Spec (.of k))) ⟶ U := Over.homMk u₀ (by simpa using hu)
  have hη𝒥 : η[𝒥].left ≫ 𝒥.hom = 𝟙 U.left := by simpa using Over.w η[𝒥]
  let z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ Z := Over.homMk (u₀ ≫ η[𝒥].left) (by
    change (u₀ ≫ η[𝒥].left) ≫ 𝒥.hom ≫ U.hom = 𝟙 _
    rw [Category.assoc, ← Category.assoc η[𝒥].left, hη𝒥]
    simpa using hu)
  let f : B ⊗ U ⟶ Z := Over.homMk D.left (by
    change D.left ≫ 𝒥.hom ≫ U.hom = pullback.fst B.hom U.hom ≫ B.hom
    rw [← Category.assoc, Over.w D]
    exact (pullback.condition (f := B.hom) (g := U.hom)).symm)
  have hL : (fibreHom u₀ hu D).left ≫ pullback.fst 𝒥.hom u₀ =
      fibreSec U.hom u₀ hu B ≫ D.left := by
    unfold fibreHom
    rw [Over.comp_left, Category.assoc, pullbackMap_left_fst, ← Category.assoc,
      fibreComp_inv_left, fibreCompInv_fst]
  have hR : (1 : B ⟶ (Over.pullback u₀).obj 𝒥).left ≫ pullback.fst 𝒥.hom u₀ =
      B.hom ≫ u₀ ≫ η[𝒥].left := by
    rw [Hom.one_def, Over.comp_left, Category.assoc, unit_pullback_left_fst]; rfl
  have hfib : fibreSec U.hom u₀ hu B ≫ D.left = B.hom ≫ u₀ ≫ η[𝒥].left := by
    rw [← hL, h, hR]
  have key := Rigidity.rigidity_over (X := B) (Y := U) (Z := Z) η[B] y₀ z₀ f (by
    apply Over.OverMorphism.ext
    exact hfib)
  have kl := congr_arg (·.left) key
  have hℓ : (lift (toUnit U ≫ η[B]) (𝟙 U) : U ⟶ B ⊗ U).left =
      (η[(Over.pullback U.hom).obj B] : 𝟙_ (Over U.left) ⟶ (Over.pullback U.hom).obj B).left := by
    apply pullback.hom_ext
    · rw [unit_pullback_left_fst]
      exact congr_arg (·.left) (lift_fst (toUnit U ≫ η[B]) (𝟙 U))
    · rw [unit_pullback_left_snd]
      exact congr_arg (·.left) (lift_snd (toUnit U ≫ η[B]) (𝟙 U))
  have hone : (η[(Over.pullback U.hom).obj B] ≫ D).left = η[𝒥].left := by
    rw [IsMonHom.one_hom]
  apply Over.OverMorphism.ext
  change D.left = (toUnit _ ≫ η[𝒥]).left
  have : D.left = pullback.snd B.hom U.hom ≫ (η[(Over.pullback U.hom).obj B] ≫ D).left := by
    have h2 : D.left = pullback.snd B.hom U.hom ≫
        (lift (toUnit U ≫ η[B]) (𝟙 U) : U ⟶ B ⊗ U).left ≫ D.left := kl
    rw [hℓ] at h2
    rw [Over.comp_left]
    exact h2
  rw [this, hone]
  rfl

end KLOS.AV

end
