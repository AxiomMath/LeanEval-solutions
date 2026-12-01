module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTGauss
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTFourDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryDivisorLocal
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition
  BoundaryFourTensorRows

/-- Exact axis-atom divisor factor, including all ramified frequencies. The two Fourier
minus signs cancel inside the actual shifted Gauss sum. -/
theorem axis {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value q (BoundaryPartialFourierDecomposition.axis κ) s n hn =
    ∑ c ∈ divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
      (↑|c| : ℂ)^(1-2*s) *
        (if (c : ZMod q)=0 then
          gaussSum κ (ZMod.stdAddChar.mulShift (n*(q:ℤ)/c : ZMod q))/(q:ℂ) else 0) := by
  simp only [BoundaryDivisorCoefficient.value, BoundaryCRTGauss.axis_fourier, Int.cast_neg, neg_neg]

/-- Exact transverse-atom divisor factor, retaining the zero-frequency support condition. -/
theorem transverse {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value q (BoundaryPartialFourierDecomposition.transverse κ) s n hn =
    ∑ c ∈ divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
      (↑|c| : ℂ)^(1-2*s) *
        (if (c : ZMod q)=0 then 0 else if (n*(q:ℤ)/c : ZMod q)=0 then κ⁻¹ (c : ZMod q) else 0) := by
  simp only [BoundaryDivisorCoefficient.value, BoundaryCRTGauss.transverse_fourier, Int.cast_neg, neg_eq_zero]

/-- The modulus-four zero row has the literal Ramanujan factor at the signed frequency. -/
theorem four_zero (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 zeroRow s n hn =
    ∑ c ∈ divisors (n*(4:ℤ)) (mul_ne_zero hn (by norm_num)),
      (↑|c| : ℂ)^(1-2*s) *
        (if (c : ZMod 4)=0 then BoundaryFourierSums.ramanujan (-(n*(4:ℤ)/c) : ZMod 4)/4 else 0) := by
  simp only [BoundaryDivisorCoefficient.value, BoundaryCRTFourDecomposition.zeroRow_fourier,
    Nat.cast_ofNat]

/-- The modulus-four unit row has its own frequency delta. -/
theorem four_unit (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 unitRow s n hn =
    ∑ c ∈ divisors (n*(4:ℤ)) (mul_ne_zero hn (by norm_num)),
      (↑|c| : ℂ)^(1-2*s) *
        (if IsUnit (c : ZMod 4) then if (n*(4:ℤ)/c : ZMod 4)=0 then 1 else 0 else 0) := by
  simp only [BoundaryDivisorCoefficient.value, BoundaryCRTFourDecomposition.unitRow_fourier,
    Nat.cast_ofNat, Int.cast_neg, neg_eq_zero]

/-- The independent modulus-four middle atom retains its independent Ramanujan contribution. -/
theorem four_middle (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 middleRow s n hn =
    ∑ c ∈ divisors (n*(4:ℤ)) (mul_ne_zero hn (by norm_num)),
      (↑|c| : ℂ)^(1-2*s) *
        (if (c : ZMod 4)=2 then BoundaryFourierSums.ramanujan (-(n*(4:ℤ)/c) : ZMod 4)/4 else 0) := by
  simp only [BoundaryDivisorCoefficient.value, BoundaryCRTFourDecomposition.middleRow_fourier,
    Nat.cast_ofNat]

/-- Modulus one contributes the full signed divisor power sum. -/
theorem one (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 1 (fun _ _ => 1) s n hn =
    ∑ c ∈ divisors n hn, (↑|c| : ℂ)^(1-2*s) := by
  unfold BoundaryDivisorCoefficient.value
  simp only [Nat.cast_one, mul_one]
  apply Finset.sum_congr rfl
  intro c _
  rw [BoundaryFourierRows.constant_row (fun _ _ => 1) (c : ZMod 1) 1 (fun _ => rfl)]
  simp only [Subsingleton.elim (-(n/c) : ZMod 1) 0, ite_true, mul_one]

end DirichletWeylBound.BoundaryDivisorLocal
