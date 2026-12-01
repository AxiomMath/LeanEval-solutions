module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.SubGrp
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

set_option maxSynthPendingDepth 3

/-!
# The kernel of a homomorphism of group objects over a base, as a group object
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {S : Scheme.{u}} {T H : Over S} [GrpObj T] [GrpObj H] (τ : T ⟶ H)

variable (H) in
/-- The unit section `S ⟶ H.left` of a group object over `S`. -/
def unitSec : S ⟶ H.left := η[H].left

/-- The kernel of `τ`, as an object over `S`. -/
def kerObj : Over S := Over.mk (pullback.fst τ.left (unitSec H) ≫ T.hom)

/-- The inclusion of the kernel. -/
def kerι : kerObj τ ⟶ T := Over.homMk (pullback.fst τ.left (unitSec H))

instance : Mono (kerι τ) := by
  haveI : Mono (unitSec H) := by
    haveI : IsSplitMono (unitSec H) :=
      IsSplitMono.mk' { retraction := H.hom, id := by simpa [unitSec] using Over.w η[H] }
    infer_instance
  haveI : Mono (kerι τ).left := inferInstanceAs (Mono (pullback.fst τ.left (unitSec H)))
  exact Over.mono_of_mono_left _

/-- Universal property of the kernel. -/
theorem exists_lift_ker [IsMonHom τ] {X : Over S} (w : X ⟶ T) (hw : w ≫ τ = 1) :
    ∃ c : X ⟶ kerObj τ, c ≫ kerι τ = w := by
  have h1 : w.left ≫ τ.left = X.hom ≫ unitSec H := by
    have := congr_arg (·.left) hw
    simpa [Hom.one_def, unitSec] using this
  refine ⟨Over.homMk (pullback.lift w.left X.hom h1) ?_, ?_⟩
  · change pullback.lift w.left X.hom h1 ≫ pullback.fst τ.left (unitSec H) ≫ T.hom = X.hom
    rw [pullback.lift_fst_assoc, Over.w w]
  · ext
    exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kerι_comp [IsMonHom τ] : kerι τ ≫ τ = 1 := by
  ext
  have h2 : unitSec H ≫ H.hom = 𝟙 S := by simpa [unitSec] using Over.w η[H]
  have h3 : pullback.snd τ.left (unitSec H) = pullback.fst τ.left (unitSec H) ≫ T.hom := by
    calc pullback.snd τ.left (unitSec H) = pullback.snd τ.left (unitSec H) ≫ unitSec H ≫ H.hom := by
          rw [h2, Category.comp_id]
      _ = pullback.fst τ.left (unitSec H) ≫ τ.left ≫ H.hom := by
          rw [← Category.assoc, ← pullback.condition, Category.assoc]
      _ = _ := by rw [Over.w τ]
  change pullback.fst τ.left (unitSec H) ≫ τ.left = (kerObj τ).hom ≫ unitSec H
  rw [pullback.condition, h3]
  rfl

include τ in
theorem exists_grpObj_ker [IsMonHom τ] : ∃ _ : GrpObj (kerObj τ), IsMonHom (kerι τ) := by
  refine exists_grpObj_isMonHom (kerι τ) ?_ ?_ ?_
  · intro X a b
    exact exists_lift_ker τ _ (by simp [MonObj.mul_comp])
  · intro X
    exact exists_lift_ker τ _ (by simp)
  · intro X a
    exact exists_lift_ker τ _ (by simp [GrpObj.inv_comp])

/-- A homomorphism whose kernel is trivial is a monomorphism. -/
theorem mono_of_kerι_eq_one [IsMonHom τ] (h : kerι τ = 1) : Mono τ := by
  refine ⟨fun {X} u v huv => ?_⟩
  have hw : (u * v⁻¹) ≫ τ = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, huv]
    simp
  obtain ⟨c, hc⟩ := exists_lift_ker τ _ hw
  rw [h, MonObj.comp_one] at hc
  have : u = v := by
    rw [← mul_inv_eq_one]; exact hc.symm
  exact this

end KLOS.AV

end
