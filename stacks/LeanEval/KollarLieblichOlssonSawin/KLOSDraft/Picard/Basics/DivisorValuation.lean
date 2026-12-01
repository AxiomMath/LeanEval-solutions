module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.DivisorStalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# Orders of vanishing and powers of the maximal ideal at a codimension-one point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem coheight_genericPoint_eq (Z : PrimeDivisor X) : Order.coheight Z.genericPoint = 1 :=
  Z.coheight_genericPoint

/-- For a nonzero element `b` of the local ring at a codimension-one point `y`,
`b ∈ 𝔪^n ↔ n ≤ ord b`. -/
theorem mem_maximalIdeal_pow_iff_le_ord {y : X} (hy : Order.coheight y = 1) (n : ℕ)
    {b : X.presheaf.stalk y} (hb : b ≠ 0) :
    b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ n ↔
      (n : ℤ) ≤ X.ord (algebraMap (X.presheaf.stalk y) X.functionField b) y := by
  haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one hy
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ n))
  have hc' : Ideal.span {c} = IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ n := hc.symm
  have hord : X.ord (algebraMap (X.presheaf.stalk y) X.functionField c) y = n :=
    ord_algebraMap_eq_of_span_eq_maximalIdeal_pow y hy c n hc'
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  have hne : IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ n ≠ ⊥ := by
    by_cases hn : n = 0
    · rw [hn, pow_zero, Ideal.one_eq_top]; exact top_ne_bot
    · exact (Ideal.pow_eq_bot hn).not.mpr (IsDiscreteValuationRing.not_a_field _)
  have hc0 : c ≠ 0 := fun h => hne (by rw [← hc', h, Ideal.span_singleton_zero])
  have hcK : algebraMap (X.presheaf.stalk y) X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hc0
  have hbK : algebraMap (X.presheaf.stalk y) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hb
  rw [← hc', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    have hr0 : r ≠ 0 := fun h => hb (by rw [h, zero_mul])
    have hrK : algebraMap (X.presheaf.stalk y) X.functionField r ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hr0
    have h1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hrK).mp ⟨r, rfl⟩
    rw [map_mul, Scheme.ord_mul hrK hcK, hord]
    omega
  · intro hle
    set z := algebraMap (X.presheaf.stalk y) X.functionField b *
      (algebraMap (X.presheaf.stalk y) X.functionField c)⁻¹ with hz
    have hz0 : z ≠ 0 := mul_ne_zero hbK (inv_ne_zero hcK)
    have hzord : X.ord z y = X.ord (algebraMap (X.presheaf.stalk y) X.functionField b) y - n := by
      rw [hz, Scheme.ord_mul hbK (inv_ne_zero hcK), ord_inv hcK, hord]
      ring
    obtain ⟨r, hr⟩ := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hz0).mpr
      (by rw [hzord]; omega)
    refine ⟨r, hinj ?_⟩
    rw [map_mul, hr, hz, inv_mul_cancel_right₀ hcK]

end KLOS

end
