module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomData
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryAtomExpansion
open Complex BoundaryAtomData

/-- Span membership supplies finitely many literal atoms, with coefficients independent of
all future analytic parameters. -/
theorem finite_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ZMod q × ZMod q → ℂ) (hK : K ∈ generated χ) :
    ∃ C : {A : ZMod q × ZMod q → ℂ // Atom q χ A} →₀ ℂ,
      (C.sum fun A z => z • A.val) = K := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  have he : Set.range (fun A : {A : ZMod q × ZMod q → ℂ // Atom q χ A} => A.val) =
      {A | Atom q χ A} := by
    ext A
    simp
  rw [he]
  exact hK

end DirichletWeylBound.BoundaryAtomExpansion
