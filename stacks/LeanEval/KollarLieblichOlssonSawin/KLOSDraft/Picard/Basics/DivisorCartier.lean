module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.DivisorValuation

set_option maxSynthPendingDepth 3

/-!
# `divisorIdeal D` is locally principal at the points where `D` is Cartier
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- A Weil divisor `D` is Cartier at `x`: there is a rational function `g` whose order along
every prime divisor through `x` is the coefficient of `D`. -/
def IsCartierAtD (D : WeilDivisor X) (x : X) : Prop :=
  ∃ g : X.functionField, g ≠ 0 ∧
    ∀ Z : PrimeDivisor X, Z.genericPoint ⤳ x → X.ord g Z.genericPoint = D.val Z

theorem le_ord_of_mem_stalkOrderIdeal (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z) {x : X}
    {b : X.presheaf.stalk x} (hb : b ∈ stalkOrderIdeal D x) (hb0 : b ≠ 0) (Z : PrimeDivisor X)
    (hZ : Z.genericPoint ⤳ x) :
    D.val Z ≤ X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) Z.genericPoint := by
  rw [stalkOrderIdeal, Submodule.mem_iInf] at hb
  have h1 := (Submodule.mem_iInf _).mp (hb Z) hZ
  rw [Ideal.mem_comap] at h1
  have hne : X.presheaf.stalkSpecializes hZ b ≠ 0 := fun h =>
    hb0 (Scheme.stalkSpecializes_injective hZ (by rw [h, map_zero]))
  have := (mem_maximalIdeal_pow_iff_le_ord Z.coheight_genericPoint _ hne).mp h1
  rw [Scheme.algebraMap_stalkSpecializes] at this
  have h2 : ((D.val Z).toNat : ℤ) = D.val Z := Int.toNat_of_nonneg (hD Z)
  omega

theorem stalkOrderIdeal_eq_span (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z) {x : X}
    (hx : IsCartierAtD D x) :
    ∃ g' : X.presheaf.stalk x, g' ≠ 0 ∧ stalkOrderIdeal D x = Ideal.span {g'} := by
  obtain ⟨g, hg0, hg⟩ := hx
  have hinj := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  have hmem : g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    refine Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord x hg0 fun y hy hyx => ?_
    have := hg (PrimeDivisor.ofCoheightOne y hy) (by simpa using hyx)
    rw [PrimeDivisor.genericPoint_ofCoheightOne] at this
    rw [this]; exact hD _
  obtain ⟨g', rfl⟩ := hmem
  have hg'0 : g' ≠ 0 := fun h => hg0 (by rw [h, map_zero])
  refine ⟨g', hg'0, le_antisymm ?_ ?_⟩
  · intro b hb
    by_cases hb0 : b = 0
    · rw [hb0]; exact Ideal.zero_mem _
    have hbK : algebraMap (X.presheaf.stalk x) X.functionField b ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hb0
    have hgK : algebraMap (X.presheaf.stalk x) X.functionField g' ≠ 0 := hg0
    set z := algebraMap (X.presheaf.stalk x) X.functionField b *
      (algebraMap (X.presheaf.stalk x) X.functionField g')⁻¹ with hz
    have hz0 : z ≠ 0 := mul_ne_zero hbK (inv_ne_zero hgK)
    obtain ⟨r, hr⟩ := Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord x hz0
      (fun y hy hyx => by
        have hZ : (PrimeDivisor.ofCoheightOne y hy).genericPoint ⤳ x := by simpa using hyx
        have h1 := le_ord_of_mem_stalkOrderIdeal D hD hb hb0 _ hZ
        have h2 := hg _ hZ
        rw [PrimeDivisor.genericPoint_ofCoheightOne] at h1 h2
        rw [hz, Scheme.ord_mul hbK (inv_ne_zero hgK), ord_inv hgK, h2]
        omega)
    rw [Ideal.mem_span_singleton']
    refine ⟨r, hinj ?_⟩
    rw [map_mul, hr, hz, inv_mul_cancel_right₀ hgK]
  · rw [Ideal.span_le, Set.singleton_subset_iff, stalkOrderIdeal, SetLike.mem_coe,
      Submodule.mem_iInf]
    intro Z
    rw [Submodule.mem_iInf]
    intro hZ
    rw [Ideal.mem_comap]
    have hne : X.presheaf.stalkSpecializes hZ g' ≠ 0 := fun h =>
      hg'0 (Scheme.stalkSpecializes_injective hZ (by rw [h, map_zero]))
    rw [mem_maximalIdeal_pow_iff_le_ord Z.coheight_genericPoint _ hne,
      Scheme.algebraMap_stalkSpecializes, hg Z hZ]
    have h2 : ((D.val Z).toNat : ℤ) = D.val Z := Int.toNat_of_nonneg (hD Z)
    omega

end KLOS

end
