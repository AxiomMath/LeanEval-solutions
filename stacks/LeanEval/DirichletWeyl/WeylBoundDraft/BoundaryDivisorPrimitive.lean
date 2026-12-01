module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorReindex
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryDivisorPrimitive
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition

/-- A primitive axis atom has the exact signed complementary-divisor character sum.
There is no coprimality condition on n; nonunit character values handle ramification. -/
theorem axis {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (hκ : κ.IsPrimitive)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value q (BoundaryPartialFourierDecomposition.axis κ) s n hn =
    ∑ d ∈ divisors n hn, (↑|(q:ℤ)*d| : ℂ)^(1-2*s) *
      (κ⁻¹ (n/d : ZMod q) * gaussSum κ ZMod.stdAddChar / (q:ℂ)) := by
  rw [BoundaryDivisorLocal.axis]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_ite, mul_zero]
  rw [SignedDivisorReindex.sum_multiples n (q:ℤ) hn (by exact_mod_cast NeZero.ne q)]
  apply Finset.sum_congr rfl
  intro d _
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hκ]
  rw [mul_comm n (q:ℤ), Int.mul_ediv_mul_of_pos n d (by exact_mod_cast NeZero.pos q)]

/-- A transverse atom is the exact signed-divisor character sum, for any character at q>1. -/
theorem transverse {q : ℕ} [NeZero q] (hq : 1 < q) (κ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value q (BoundaryPartialFourierDecomposition.transverse κ) s n hn =
    ∑ d ∈ divisors n hn, (↑|d| : ℂ)^(1-2*s) * κ⁻¹ (d : ZMod q) := by
  have : Fact (1 < q) := ⟨hq⟩
  calc
    _ = ∑ c ∈ divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
        if (q:ℤ) ∣ n*(q:ℤ)/c then (↑|c|:ℂ)^(1-2*s)*κ⁻¹ (c : ZMod q) else 0 := by
      rw [BoundaryDivisorLocal.transverse]
      apply Finset.sum_congr rfl
      intro c _
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd (n*(q:ℤ)/c) q]
      by_cases hc : (c : ZMod q)=0
      · have hz : κ⁻¹ (0 : ZMod q) = 0 := (κ⁻¹).map_nonunit not_isUnit_zero
        simp only [hc, hz, mul_zero, ite_self]
      · simp only [hc, ite_false, mul_ite, mul_zero]
    _ = _ := SignedDivisorReindex.sum_frequency n (q:ℤ) hn
      (by exact_mod_cast NeZero.ne q) (fun c => (↑|c|:ℂ)^(1-2*s)*κ⁻¹ (c : ZMod q))

end DirichletWeylBound.BoundaryDivisorPrimitive
