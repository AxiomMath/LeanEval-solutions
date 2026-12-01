module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

set_option maxSynthPendingDepth 3

/-!
# Local rings as subrings of the function field, and orders of vanishing

For an integral locally noetherian scheme `X` and `y : X`, `KLOS.loc y ⊆ K(X)` is the image of the
local ring `𝒪_{X,y}`. For a point of codimension one `ord_y` is nonnegative on `loc y`, and vanishes
there exactly on the units; Krull's principal ideal theorem gives codimension-one points in the
zero locus of a nonunit.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The local ring at `y`, as a subring of the function field. -/
def loc (y : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk y) X.functionField).range

/-- `f ∈ K(X)` is a unit of the local ring at `y`. -/
def IsUnitAt (y : X) (f : X.functionField) : Prop := f ∈ loc y ∧ f⁻¹ ∈ loc y

theorem algebraMap_mem_loc (y : X) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk y) X.functionField a ∈ loc y := ⟨a, rfl⟩

theorem algebraMap_stalkSpecializes {c y : X} (h : c ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk c) X.functionField ((X.presheaf.stalkSpecializes h).hom a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

theorem isUnitAt_algebraMap_iff {y : X} {a : X.presheaf.stalk y} (ha : a ≠ 0) :
    IsUnitAt y (algebraMap (X.presheaf.stalk y) X.functionField a) ↔ IsUnit a := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  have hf0 : algebraMap (X.presheaf.stalk y) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr ha
  constructor
  · rintro ⟨-, b, hb⟩
    refine isUnit_iff_exists_inv.mpr ⟨b, hinj ?_⟩
    rw [map_mul, hb, map_one, mul_inv_cancel₀ hf0]
  · intro hu
    refine ⟨algebraMap_mem_loc y a, ↑hu.unit⁻¹, ?_⟩
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, IsUnit.mul_val_inv, map_one]

theorem ord_algebraMap {y : X} (hy : coheight y = 1) {a : X.presheaf.stalk y} (ha : a ≠ 0) :
    X.ord (algebraMap (X.presheaf.stalk y) X.functionField a) y =
      ((Ring.ord (X.presheaf.stalk y) a).toNat : ℤ) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  have hf0 : algebraMap (X.presheaf.stalk y) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr ha
  have hnz : a ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero ha
  rw [Scheme.ord_eq_iff hy hf0]
  change Ring.ordFrac (X.presheaf.stalk y) _ = _
  rw [Ring.ordFrac_eq_ord _ ha]
  exact Ring.ordMonoidWithZeroHom_eq_coe _ hnz (ENat.coe_toNat (Ring.ord_ne_top hnz)).symm

theorem ring_ord_eq_zero_iff {R : Type*} [CommRing R] {a : R} : Ring.ord R a = 0 ↔ IsUnit a := by
  rw [Ring.ord, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
    Ideal.span_singleton_eq_top]

/-- Generization gives inclusion of local rings. -/
theorem loc_mono {c y : X} (h : y ∈ closure {c}) : loc y ≤ loc c := by
  rintro _ ⟨a, rfl⟩
  rw [← algebraMap_stalkSpecializes (specializes_iff_mem_closure.mpr h)]
  exact algebraMap_mem_loc _ _

/-- A function without poles at a codimension-one point has nonnegative order. -/
theorem ord_nonneg_of_mem_loc {y : X} (hy : coheight y = 1) {f : X.functionField}
    (hf : f ∈ loc y) : 0 ≤ X.ord f y := by
  obtain ⟨a, rfl⟩ := hf
  by_cases ha : a = 0
  · simp [ha]
  · rw [ord_algebraMap hy ha]
    exact Int.natCast_nonneg _

/-- Among functions in the local ring at a codimension-one point, the units are exactly those of
order zero. -/
theorem ord_eq_zero_iff_isUnitAt {y : X} (hy : coheight y = 1) {f : X.functionField}
    (hf : f ∈ loc y) (hf0 : f ≠ 0) : X.ord f y = 0 ↔ IsUnitAt y f := by
  obtain ⟨a, rfl⟩ := hf
  have ha : a ≠ 0 := by rintro rfl; simp at hf0
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have hnz : a ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero ha
  rw [ord_algebraMap hy ha, isUnitAt_algebraMap_iff ha, ← ring_ord_eq_zero_iff, Nat.cast_eq_zero,
    ENat.toNat_eq_zero]
  simp [Ring.ord_ne_top hnz]

theorem ord_eq_zero_of_isUnitAt {y : X} {f : X.functionField} (hf : IsUnitAt y f) :
    X.ord f y = 0 := by
  by_cases hy : coheight y = 1
  · by_cases hf0 : f = 0
    · simp [hf0]
    · exact (ord_eq_zero_iff_isUnitAt hy hf.1 hf0).mpr hf
  · simp [hy]

/-- Krull's principal ideal theorem: a nonzero nonunit `f` of `𝒪_{X,x}` vanishes at a point `c`
of codimension one generalizing `x`. -/
theorem exists_coheight_one_of_not_isUnitAt {x : X} {f : X.functionField} (hf : f ∈ loc x)
    (hf0 : f ≠ 0) (hu : ¬ IsUnitAt x f) :
    ∃ c : X, coheight c = 1 ∧ x ∈ closure {c} ∧ f ∈ loc c ∧ ¬ IsUnitAt c f := by
  obtain ⟨a, rfl⟩ := hf
  have ha : a ≠ 0 := by rintro rfl; simp at hf0
  rw [isUnitAt_algebraMap_iff ha] at hu
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
    (J := IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    ((Ideal.span_singleton_le_iff_mem _).mpr ((IsLocalRing.mem_maximalIdeal a).mpr hu))
  have hqp : q.IsPrime := hq.1.1
  have haq : a ∈ q := (Ideal.span_singleton_le_iff_mem _).mp hq.1.2
  have hq1 : q.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact ha ((Submodule.mem_bot _).mp haq)
  let P : Spec (X.presheaf.stalk x) := ⟨q, hqp⟩
  let g := X.fromSpecStalk x
  have hemb : Topology.IsEmbedding g := g.isEmbedding
  set c := g P with hc
  have hcx : c ⤳ x := by
    have : c ∈ Set.range g := ⟨P, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  refine ⟨c, ?_, specializes_iff_mem_closure.mp hcx, algebraMap_stalkSpecializes hcx a ▸
    algebraMap_mem_loc _ _, ?_⟩
  · -- `coheight c = coheight P = height q = 1`
    have hmono : StrictMono g := by
      intro u v huv
      refine lt_of_le_not_ge (huv.le.map g.continuous) fun h ↦ huv.not_ge ?_
      exact hemb.isInducing.specializes_iff.mp h
    rw [hc, ← Order.coheight_eq_of_strictMono g hmono, ← idealHeight_eq_coheight]
    · exact hq1
    · intro u v huv
      have hgu : g u ⤳ x := by
        have : g u ∈ Set.range g := ⟨u, rfl⟩
        rwa [Scheme.range_fromSpecStalk] at this
      have hv : v ⤳ x := Specializes.trans (show v ⤳ g u from huv.le) hgu
      have : v ∈ Set.range g := by rwa [Scheme.range_fromSpecStalk]
      obtain ⟨w, rfl⟩ := this
      refine ⟨w, lt_of_le_not_ge ?_ fun h ↦ huv.not_ge (h.map g.continuous), rfl⟩
      exact hemb.isInducing.specializes_iff.mp huv.le
  · -- the image of `a` in `𝒪_{X,c}` lies in the maximal ideal
    have hpt : Spec.map (X.presheaf.stalkSpecializes hcx) (IsLocalRing.closedPoint _) = P := by
      apply hemb.injective
      change (Spec.map (X.presheaf.stalkSpecializes hcx) ≫ X.fromSpecStalk x)
        (IsLocalRing.closedPoint _) = c
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_closedPoint]
    have hmem : (X.presheaf.stalkSpecializes hcx).hom a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk c) := by
      have : a ∈ (Spec.map (X.presheaf.stalkSpecializes hcx)
          (IsLocalRing.closedPoint _)).asIdeal := by rw [hpt]; exact haq
      exact this
    have hne : (X.presheaf.stalkSpecializes hcx).hom a ≠ 0 := by
      intro h0
      apply hf0
      rw [← algebraMap_stalkSpecializes hcx, h0, map_zero]
    rw [← algebraMap_stalkSpecializes hcx, isUnitAt_algebraMap_iff hne]
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem

end KLOS

end
