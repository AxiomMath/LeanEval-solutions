module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Hartogs
import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.HeightOnePrimeDictionary
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes

set_option maxSynthPendingDepth 3

/-!
# A nonzero non-unit of a local ring lies in a height-one prime (Krull), geometrically

For a nonzero `g` in the maximal ideal of `𝒪_{X,x}` there is a prime divisor `y` through `x`
(`y ⤳ x`, `coheight y = 1`) along which `g` vanishes: `0 < ord_y g`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_prime_divisor_through (hnorm : AlgebraicGeometry.IsNormal X) (x : X)
    {g : X.presheaf.stalk x} (hg : g ≠ 0) (hm : g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ y : X, coheight y = 1 ∧ y ⤳ x ∧
      0 < X.ord (algebraMap (X.presheaf.stalk x) X.functionField g) y := by
  obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {g} ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) from
      (Ideal.span_singleton_le_iff_mem _).mpr hm)
  haveI : q.IsPrime := hq.1.1
  have hq1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq
  have hgq : g ∈ q := hq.1.2 (Ideal.mem_span_singleton_self g)
  have hq0 : q.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact hg (by simpa using hgq)
  have hq2 : q.height = 1 := by
    have : 0 < q.height := pos_iff_ne_zero.mpr hq0
    exact le_antisymm hq1 (Order.one_le_iff_pos.mpr this)
  let p : Stacks.Chow.HeightOnePrime (X.presheaf.stalk x) := ⟨⟨q, inferInstance⟩, hq2⟩
  let y := Stacks.Chow.pointOfHeightOnePrime p
  have hyx : y ⤳ x := Stacks.Chow.pointOfHeightOnePrime_specializes p
  have hy1 : coheight y = 1 := Stacks.Chow.coheight_pointOfHeightOnePrime p
  refine ⟨y, hy1, hyx, ?_⟩
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk (X := X) hy1
  letI : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk y) q :=
    Stacks.Chow.isLocalization_stalk_of_specializes hyx ⟨q, inferInstance⟩ rfl
  have hmaxy : algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y) g ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk y) q g).mpr hgq
  have hcompat : algebraMap (X.presheaf.stalk x) X.functionField g =
      algebraMap (X.presheaf.stalk y) X.functionField
        (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y) g) := by
    change (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom g =
      (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom
        ((X.presheaf.stalkSpecializes hyx).hom g)
    rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hg0 : algebraMap (X.presheaf.stalk x) X.functionField g ≠ 0 := by
    simpa using hg
  have ha0 : algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y) g ≠ 0 := by
    intro h; rw [h, map_zero] at hcompat; exact hg0 hcompat
  rw [hcompat]
  exact Stacks.BombieriStepanov.one_le_ord_algebraMap hy1 ha0 hmaxy

theorem algebraMap_stalkSpecializes {x y : X} (hyx : y ⤳ x) (b : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.stalkSpecializes hyx).hom b) =
      algebraMap (X.presheaf.stalk x) X.functionField b := by
  change (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom
      ((X.presheaf.stalkSpecializes hyx).hom b) =
    (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom b
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

end KLOS.Pcore

end
