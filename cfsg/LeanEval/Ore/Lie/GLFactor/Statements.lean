module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# GL_n factorisation layer (definitions only; no `sorry`) — shared by PSL-small, PSp-small, Ω-small

`A = D * C⁻¹` with `D`, `C` conjugate in `GL_n(K)` and both in a regularity class `R`.
Numerics (`numerics/sp-small/glfac.py`, exhaustive over GL_n(q), orbits of conjugation; "not covered" =
classes of `SL_n(q)` that are NOT of the form `D C⁻¹` with `D ~ C` in some class of `R`):

| R \ (q,n)               | (3,2)                     | (2,3)        | (3,3)        | (2,4)        |
|-------------------------|---------------------------|--------------|--------------|--------------|
| all classes             | none                      | none         | none         | none         |
| cyclic (minpoly=charpoly)| none                     | none         | none         | none         |
| Siegel-regular          | −1, transvections         | transvections| transvections| transvections|
| Siegel-regular cyclic   | −1, transvections         | transvections| transvections| transvections|
(also (q,n) = (5,2): Siegel-regular covers everything; sampled: Sp4(3),Sp4(5),Sp6(2),Sp6(3),Sp8(2) Gauss route OK.)

"Siegel-regular": `B ↦ s B sᵀ − B` injective on symmetric `B` (no eigenvalue pair with `λ_i λ_j = 1`,
in particular no eigenvalue `±1` and no reciprocal pair; a Singer cycle is Siegel-regular except (n,q)=(2,2)).
The cyclic statement is Thompson's commutator theorem in disguise (`A = [x, D]`, `D` cyclic).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- `s` is Siegel-regular: `B ↦ s * B * sᵀ - B` has trivial kernel on symmetric matrices. -/
@[expose] def GLF.SiegelRegular {n : ℕ} {K : Type} [Field K] (s : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → s * B * sᵀ = B → B = 0

end CFSG.LeanEval.Ore
