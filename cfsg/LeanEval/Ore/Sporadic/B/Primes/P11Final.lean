module

public import LeanEval.Ore.Sporadic.B.Primes.P11Gen
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.Slp11A.Fact

/-!
# B-P, `p = 11`: the final tuple

The kernel-checked 11-tuple together with its two commutator witnesses.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic

/-- The kernel-checked 11-tuple together with its two commutator witnesses (B-W's final program,
registers y=268, x0=402, x1=525, x2=540, x3=427, n=776, a2=2072, b2=2073, a1=2225, b1=2226). -/
theorem B11_tuple_proved : ∃ y x0 x1 x2 x3 n : B, Sym5Parts y x0 x1 x2 x3 ∧ n * y * n⁻¹ = y ^ 2 ∧
    n * x0 = x0 * n ∧ n * x1 = x1 * n ∧ n * x2 = x2 * n ∧ n * x3 = x3 * n ∧
    y * x0 ∈ commutatorSet B ∧ y * (x0 * x1 * x2) ∈ commutatorSet B := by
  obtain ⟨y, x0, x1, x2, x3, n, a2, b2, a1, b1, hy, hyne, s0, s1, s2, s3, b0, bb1, bb2, c02, c03, c13,
    y0, y1, y2, y3, ne02, nn, n0, n1, n2, n3, cm2, cm1⟩ := Slp11A.witness_ok
  exact ⟨y, x0, x1, x2, x3, n, ⟨hy, hyne, s0, s1, s2, s3, b0, bb1, bb2, c02, c03, c13, y0, y1, y2,
    y3, ne02⟩, nn, n0, n1, n2, n3, mem_commutatorSet_of_mul_eq cm1,
    mem_commutatorSet_of_mul_eq cm2⟩

end CFSG.LeanEval.Ore
