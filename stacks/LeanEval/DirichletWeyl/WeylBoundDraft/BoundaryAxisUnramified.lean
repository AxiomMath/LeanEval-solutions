module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorPrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedShiftedDivisor
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedCharacterDivisorConvolution

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryAxisUnramified
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- Exact modulus/Gauss normalization of the pure axis, including modulus one. -/
def normalization {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q:ℂ)^(1-2*s)*(gaussSum κ ZMod.stdAddChar/(q:ℂ))

/-- Reindexing the literal axis row needs no primitive-character assumption. -/
theorem shifted {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n≠0) :
    BoundaryDivisorCoefficient.value q (axis κ) s n hn =
      ∑ d ∈ divisors n hn, (↑|(q:ℤ)*d|:ℂ)^(1-2*s) *
        (gaussSum κ (ZMod.stdAddChar.mulShift (n/d : ZMod q))/(q:ℂ)) := by
  rw [BoundaryDivisorLocal.axis]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,mul_ite,mul_zero]
  rw [SignedDivisorReindex.sum_multiples n (q:ℤ) hn (by exact_mod_cast NeZero.ne q)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_comm n (q:ℤ),Int.mul_ediv_mul_of_pos n d (by exact_mod_cast NeZero.pos q)]

/-- At a unit frequency the pure-axis Gauss shift is valid for every character. -/
theorem value_of_unit {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n≠0) (hu : IsUnit (n : ZMod q)) :
    BoundaryDivisorCoefficient.value q (axis κ) s n hn = normalization κ s *
      SignedCharacterDivisorConvolution.value κ⁻¹ (1 : DirichletCharacter ℂ 1) s n hn := by
  have h1 (z : ZMod 1) : (1 : DirichletCharacter ℂ 1) z = 1 := by
    rw [Subsingleton.elim z 1,map_one]
  rw [shifted,normalization,SignedCharacterDivisorConvolution.value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [BoundaryMixedShiftedDivisor.gauss_unit κ
    (SignedDivisorUnits.divisor_quotient hu ((mem_divisors _ _ _).mp hd)).2,
    BoundaryMixedNormalization.power,h1,mul_one]
  ring

/-- The actual original character multiplier eliminates every nonunit obstruction. -/
theorem twisted_value {q : ℕ} [NeZero q] (χ κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod q))*BoundaryDivisorCoefficient.value q (axis κ) s n hn =
      conj (χ (n : ZMod q))*(normalization κ s *
        SignedCharacterDivisorConvolution.value κ⁻¹ (1 : DirichletCharacter ℂ 1) s n hn) := by
  by_cases hu : IsUnit (n : ZMod q)
  · rw [value_of_unit κ s n hn hu]
  · rw [χ.map_nonunit hu,map_zero,zero_mul,zero_mul]

/-- The original multiplier stays at n while the physical Fourier mode is reversed. -/
theorem twisted_negative {q : ℕ} [NeZero q] (χ κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod q))*BoundaryDivisorCoefficient.value q (axis κ) s (-n) (neg_ne_zero.mpr hn) =
      conj (χ (n : ZMod q))*(normalization κ s *
        SignedCharacterDivisorConvolution.value κ⁻¹ (1 : DirichletCharacter ℂ 1) s (-n) (neg_ne_zero.mpr hn)) := by
  by_cases hu : IsUnit (n : ZMod q)
  · rw [value_of_unit κ s (-n) (neg_ne_zero.mpr hn) (by simpa only [Int.cast_neg] using hu.neg)]
  · rw [χ.map_nonunit hu,map_zero,zero_mul,zero_mul]

end DirichletWeylBound.BoundaryAxisUnramified
