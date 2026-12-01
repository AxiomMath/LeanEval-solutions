module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Kernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Points
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedCharacteristicZeroGeneral
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Triviality of a kernel can be checked on points over an algebraically closed field
(characteristic zero, by Cartier's theorem)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {L : Type u} [Field L] [CharZero L] (Ω : Type u) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
  {T H : Over (Spec (.of L))} [GrpObj T] [GrpObj H] (τ : T ⟶ H) [IsMonHom τ]

/-- Cartier: the base change to `Ω` of the kernel is reduced. -/
theorem isReduced_ker_baseChange :
    IsReduced (pullback (kerObj τ).hom (specΩ Ω)) := by
  obtain ⟨g, -⟩ := exists_grpObj_ker τ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  letI : GrpObj (Over.mk (pullback.snd (kerObj τ).hom (specΩ Ω))) :=
    inferInstanceAs (GrpObj ((Over.pullback (specΩ Ω)).obj (kerObj τ)))
  exact isReduced_of_grpObj_of_charZero Ω (pullback (kerObj τ).hom (specΩ Ω))
    (pullback.snd (kerObj τ).hom (specΩ Ω))

theorem kerι_eq_one [IsSeparated T.hom] [IsSeparated H.hom] [LocallyOfFiniteType T.hom]
    (hpt : ∀ a : Spec (.of Ω) ⟶ T.left, a ≫ T.hom = specΩ Ω →
      a ≫ τ.left = specΩ Ω ≫ unitSec H → a = specΩ Ω ≫ unitSec T) : kerι τ = 1 := by
  haveI : IsClosedImmersion (unitSec H) := by
    haveI : IsClosedImmersion η[H].left := inferInstance
    exact this
  haveI : LocallyOfFiniteType (kerObj τ).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst τ.left (unitSec H) ≫ T.hom))
  refine hom_ext_of_points Ω (kerι τ) 1 (isReduced_ker_baseChange Ω τ) fun a ha => ?_
  have hc := congr_arg (·.left) (kerι_comp τ)
  have hc' : pullback.fst τ.left (unitSec H) ≫ τ.left = (kerObj τ).hom ≫ unitSec H := by
    have := hc
    rw [Hom.one_def] at this
    exact this
  have h1 : (1 : kerObj τ ⟶ T).left = (kerObj τ).hom ≫ unitSec T := by
    rw [Hom.one_def]; rfl
  rw [h1, ← Category.assoc, ha]
  refine hpt (a ≫ (kerι τ).left) ?_ ?_
  · rw [Category.assoc, Over.w (kerι τ)]; exact ha
  · rw [Category.assoc]
    exact (congr_arg (a ≫ ·) hc').trans (by rw [← Category.assoc, ha])

end KLOS.AV

end
