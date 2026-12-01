module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorPrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRamanujan
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorMiddle

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryDivisorRamanujan
open Complex BinaryThetaDivisorCoefficients BoundaryFourTensorRows

/-- Signed divisor factor of the zero row at four. -/
def fourZero (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, (↑|(4 : ℤ)*d| : ℂ)^(1-2*s) *
    (if (4 : ℤ) ∣ n/d then (1/2 : ℂ) else if (2 : ℤ) ∣ n/d then -1/2 else 0)

/-- Signed odd-divisor factor of the unit row at four. -/
def fourUnit (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, if ¬(2 : ℤ) ∣ d then (↑|d| : ℂ)^(1-2*s) else 0

/-- Independent middle-row factor; the sign still detects the quotient's parity. -/
def fourMiddle (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, if ¬(2 : ℤ) ∣ d then
    (↑|(2 : ℤ)*d| : ℂ)^(1-2*s) * (if (2 : ℤ) ∣ n/d then (1/2 : ℂ) else -1/2) else 0

/-- Prime principal-character axis factor, including the zero-frequency exception. -/
def primeAxis (p : ℕ) (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, (↑|(p : ℤ)*d| : ℂ)^(1-2*s) *
    (if (p : ℤ) ∣ n/d then ((p : ℂ)-1)/p else -1/p)

/-- Prime principal-character transverse factor with every bad-prime divisor removed explicitly. -/
def primeTransverse (p : ℕ) (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, if ¬(p : ℤ) ∣ d then (↑|d| : ℂ)^(1-2*s) else 0

/-- Exact zero-row arithmetic factor at four for all nonzero signed modes. -/
theorem four_zero (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 zeroRow s n hn = fourZero s n hn := by
  rw [BoundaryDivisorLocal.four_zero]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, mul_ite, mul_zero]
  rw [SignedDivisorReindex.sum_multiples n 4 hn (by norm_num)]
  unfold fourZero
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm n (4 : ℤ), Int.mul_ediv_mul_of_pos n d (by norm_num)]
  simp only [Int.cast_neg]
  rw [BoundaryRamanujan.four_int]

/-- Exact unit-row arithmetic factor at four, without a coprimality assumption on n. -/
theorem four_unit (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 unitRow s n hn = fourUnit s n hn := by
  rw [BoundaryDivisorLocal.four_unit]
  calc
    _ = ∑ c ∈ divisors (n*4) (mul_ne_zero hn (by norm_num)),
      if (4 : ℤ) ∣ n*4/c then (if ¬(2 : ℤ) ∣ c then (↑|c| : ℂ)^(1-2*s) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [BoundaryTwoAdic.unit_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
      split_ifs <;> simp
    _ = _ := SignedDivisorReindex.sum_frequency n 4 hn (by norm_num) _

/-- Exact middle-row arithmetic factor at four with its independent signed contribution. -/
theorem four_middle (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value 4 middleRow s n hn = fourMiddle s n hn := by
  rw [BoundaryDivisorLocal.four_middle]
  simp only [mul_ite, mul_zero]
  rw [SignedDivisorMiddle.sum n hn]
  unfold fourMiddle
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : ¬(2 : ℤ) ∣ d
  · simp only [hd]
    rw [show n*4 = 2*(n*2) by ring, Int.mul_ediv_mul_of_pos (n*2) d (by norm_num)]
    have hdvd : d ∣ n := (mem_divisors _ _ _).mp ‹d ∈ divisors n hn›
    rw [mul_comm n (2 : ℤ), Int.mul_ediv_assoc 2 hdvd]
    simp only [Int.cast_neg]
    rw [BoundaryRamanujan.four_int]
    have h4 : (4 : ℤ) ∣ 2*(n/d) ↔ (2 : ℤ) ∣ n/d := by omega
    simp only [h4, dvd_mul_right, ite_true]
  · simp only [hd, ite_false]

/-- Exact principal-character prime axis factor, also at frequencies divisible by p. -/
theorem prime_axis {p : ℕ} [Fact p.Prime] (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value p (BoundaryPartialFourierDecomposition.axis 1) s n hn =
      primeAxis p s n hn := by
  rw [BoundaryDivisorLocal.axis]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_ite, mul_zero]
  rw [SignedDivisorReindex.sum_multiples n (p:ℤ) hn (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  unfold primeAxis
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm n (p:ℤ), Int.mul_ediv_mul_of_pos n d (by exact_mod_cast (Fact.out : p.Prime).pos)]
  rw [BoundaryRamanujan.prime_gauss]

/-- Exact principal-character prime transverse factor. -/
theorem prime_transverse {p : ℕ} [Fact p.Prime] (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value p (BoundaryPartialFourierDecomposition.transverse 1) s n hn =
      primeTransverse p s n hn := by
  rw [BoundaryDivisorPrimitive.transverse (Fact.out : p.Prime).one_lt]
  unfold primeTransverse
  apply Finset.sum_congr rfl
  intro d _
  simp only [inv_one]
  by_cases hd : (d : ZMod p) = 0
  · rw [(1 : DirichletCharacter ℂ p).map_nonunit (hd ▸ not_isUnit_zero)]
    simp only [mul_zero, (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd, not_true_eq_false, ite_false]
  · have hu : IsUnit (d : ZMod p) := isUnit_iff_ne_zero.mpr hd
    rw [MulChar.one_apply hu]
    simp [mul_one, (ZMod.intCast_zmod_eq_zero_iff_dvd d p).not.mp hd]
end DirichletWeylBound.BoundaryDivisorRamanujan
