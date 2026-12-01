module

/-! # HS: table entries

The structure `TE` of a coded group element (point table and inverse table) used in the HS enumeration, with decidable equality `TE.beq`.
-/

public section

namespace CFSG.LeanEval.Ore.HS

/-- A pair of coded point tables: a group element and its inverse. -/
structure TE where
  F : Nat
  I : Nat

@[expose] def TE0 : TE := ⟨0, 0⟩

@[expose] def TE.beq (x y : TE) : Bool := x.F == y.F && x.I == y.I

theorem TE.beq_eq {x y : TE} : x.beq y = true ↔ x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [TE.beq]

end CFSG.LeanEval.Ore.HS
