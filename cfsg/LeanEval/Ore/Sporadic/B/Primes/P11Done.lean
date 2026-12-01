module

public import LeanEval.Ore.Sporadic.B.Primes.P11Gen
public import LeanEval.Ore.Sporadic.B.Slp11.Fact
public import LeanEval.Ore.Sporadic.B.Slp47.Fact

/-!
# B-P, `p = 11` and `47`: the kernel-checked witnesses

Packaged existence statements for the 11-tuple and the 47:23 normaliser witness.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic

/-- The kernel-checked 11-tuple (B-W program, registers 268, 402, 525, 540, 427, 776). -/
theorem B11_parts_proved : ∃ y x0 x1 x2 x3 n : B, Sym5Parts y x0 x1 x2 x3 ∧
    n * y * n⁻¹ = y ^ 2 ∧ n * x0 = x0 * n ∧ n * x1 = x1 * n ∧ n * x2 = x2 * n ∧
    n * x3 = x3 * n := by
  obtain ⟨y, x0, x1, x2, x3, n, hy, hyne, s0, s1, s2, s3, b0, b1, b2, c02, c03, c13, y0, y1, y2,
    y3, ne02, nn, n0, n1, n2, n3⟩ := Slp11.witness_ok
  exact ⟨y, x0, x1, x2, x3, n, ⟨hy, hyne, s0, s1, s2, s3, b0, b1, b2, c02, c03, c13, y0, y1, y2,
    y3, ne02⟩, nn, n0, n1, n2, n3⟩

/-- The kernel-checked 47:23 witness, in the shape used by `B47_cover`. -/
theorem B47_witness_proved : ∃ t x : B, orderOf t = 47 ∧ x * t * x⁻¹ = t ^ 2 :=
  Slp47.B47_witness_ok

end CFSG.LeanEval.Ore
