module

public import Mathlib.Data.Nat.Bitwise

/-!
# 27×27 matrices over `F₄ = F₂[ω]` as pairs of packed bit matrices

A matrix `A = L + H ω` is the pair `(L, H)` of Nats; entry `(a, b)` is bit `27 * a + b`.
`mulC` is the kernel-friendly product.
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

/-- Row `j` of a packed bit matrix. -/
@[expose] def rowOf (B j : ℕ) : ℕ := (B >>> (27 * j)) &&& (2 ^ 27 - 1)

/-- Row `i` of the `F₂` product. -/
@[expose] def crow (A B i : ℕ) : ℕ :=
  (List.range 27).foldl (fun acc j => if A.testBit (27 * i + j) then acc ^^^ rowOf B j else acc) 0

@[expose] def ofRows (rs : List ℕ) : ℕ := rs.foldr (fun r acc => r ||| (acc <<< 27)) 0

/-- The `F₂` product of packed `27 × 27` bit matrices. -/
@[expose] def mul2 (A B : ℕ) : ℕ := ofRows ((List.range 27).map (crow A B))

/-- The `F₄` product of `L + H ω` matrices. -/
@[expose] def mulC (A B : ℕ × ℕ) : ℕ × ℕ :=
  (mul2 A.1 B.1 ^^^ mul2 A.2 B.2, mul2 A.1 B.2 ^^^ mul2 A.2 B.1 ^^^ mul2 A.2 B.2)

end CFSG.LeanEval.Ore.E6Two
