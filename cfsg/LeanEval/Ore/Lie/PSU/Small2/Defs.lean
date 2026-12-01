module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Shared definitions for the small-`q` PSU route (tasks/psu-small.md, piece P0)

* `frev p`: monic reciprocal polynomial (roots inverted).
* `UReg σ f`: unitary regularity of a characteristic polynomial: no roots `α, β` with `α · σ β = 1`,
  phrased as coprimality of `f` with the monic reciprocal of `f.map σ`.
* `IsTransv A`: `A` is a transvection.
* `NonPrimary M`: the characteristic polynomial splits into two coprime factors of positive degree.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- monic reciprocal -/
@[expose] noncomputable def frev (p : K[X]) : K[X] := C (p.coeff 0)⁻¹ * p.reverse

/-- unitary regularity of a characteristic polynomial -/
@[expose] def UReg (σ : K →+* K) (f : K[X]) : Prop := IsCoprime f (frev (f.map σ))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A` is a transvection -/
@[expose] def IsTransv (A : Matrix ι ι K) : Prop := (A - 1).rank = 1 ∧ (A - 1) * (A - 1) = 0

/-- the characteristic polynomial has two coprime factors of positive degree -/
@[expose] def NonPrimary (M : Matrix ι ι K) : Prop :=
  ∃ p r : K[X], IsCoprime p r ∧ 0 < p.natDegree ∧ 0 < r.natDegree ∧ M.charpoly = p * r

end CFSG.LeanEval.Ore.SUn.Small2
