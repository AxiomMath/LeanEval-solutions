module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffinePlaces
public import LeanEval.Chowla.ChowlaDraft.KummerAffineTwistCount
public import LeanEval.Chowla.ChowlaDraft.KummerTwistCharacterSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Square-root cancellation for Kummer character sums

Square-root cancellation `norm_kummerRegular_character_sum_le` on the full root-exclusion locus, from the point count of the Kummer cover.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open scoped BigOperators Classical
variable {k ι : Type*} [Field k] [Fintype k] [Fintype ι]

/-- The actual Kummer cover gives square-root cancellation on the full root-exclusion
locus; its explicit constant is uniform in every unit scalar twist. -/
theorem norm_kummerRegular_character_sum_le (D : KummerCoverData k ι)
    (p n : ℕ) [Fact p.Prime] [CharP k p]
    (θ : MulChar k ℂ) (hθ : θ≠1) (hθm : θ^D.m=1)
    (hm : D.m ∣ Nat.card k-1) (hcard : Nat.card k=(p^n)^2)
    (hr : (D.m^2*(∑ i, D.exponent i)+3)^2 < p^n) :
    ‖∑ x : KummerRegularBase D, θ (D.rhsPolynomial.eval x)‖ ≤
      ((2*(D.m^2*(∑ i, D.exponent i)+1)+1+Fintype.card ι : ℕ) : ℝ)*(p^n : ℕ) := by
  let χ : kˣ →* ℂ := θ.toMonoidHom.comp (Units.coeHom k)
  have hχ : χ≠1 := by
    intro h
    apply hθ
    apply MulChar.ext
    intro u
    have hh := congrArg (fun φ : kˣ →* ℂ => φ u) h
    simpa only [χ,MonoidHom.comp_apply,Units.coeHom_apply,MulChar.coe_toMonoidHom,MonoidHom.one_apply,MulChar.one_apply_coe] using hh
  have hpow (u : kˣ) : χ u^D.m=1 := by
    have hh := congrArg (fun η : MulChar k ℂ => η u) hθm
    simpa only [χ,MonoidHom.comp_apply,Units.coeHom_apply,MulChar.coe_toMonoidHom,MulChar.pow_apply_coe,MulChar.one_apply_coe] using hh
  have hsqrt : Real.sqrt (Nat.card k : ℝ)=(p^n : ℕ) := by
    rw [hcard,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have hN : Fintype.card ι ≤ Nat.card k := by
    simpa only [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective D.point D.point_injective
  have hbase : (Nat.card k : ℝ)-Fintype.card ι ≤ Fintype.card (KummerRegularBase D) := by
    rw [← Nat.card_eq_fintype_card (α := KummerRegularBase D),card_kummerRegularBase,Nat.cast_sub hN]
  have hs := norm_kummer_unit_character_sum_le_sqrt k hm (kummerRegularValue D) χ hχ hpow
    (Q := Nat.card k) (c := (2*(D.m^2*(∑ i,D.exponent i)+1)+1 : ℕ))
    (d := Fintype.card ι) (by exact_mod_cast (Nat.card_pos : 0< Nat.card k))
    (Nat.cast_nonneg _) ?_ hbase
  · simpa only [χ,MonoidHom.comp_apply,Units.coeHom_apply,MulChar.coe_toMonoidHom,
      kummerRegularValue,Units.val_mk0,hsqrt,Nat.cast_add] using hs
  · intro g
    rw [kummerClassTwistCount,hsqrt]
    exact_mod_cast (kummerRegularTwistCount_le D (Quotient.out g)⁻¹).trans
      (kummerAffinePoint_card_le (D.unitTwist (Quotient.out g)⁻¹) p n hcard hr)
end
end ChowlaAndTwinPrimeOverFqT
