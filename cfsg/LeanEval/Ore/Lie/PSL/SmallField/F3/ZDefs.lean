module

public import LeanEval.Ore.Lie.PSL.SmallField.RegBlk
public import LeanEval.Ore.Lie.PSL.CyclicFactor
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# `F₃` chain (architecture Z): the mixed class `(X-1)^{m-2}(X²+1)`

`ClsZ B`: `B` is cyclic with characteristic polynomial `(X-1)^{m-2} (X²+1)`; over `F₃` the factor `X²+1`
is irreducible, so the centraliser `K[B]^×` has surjective determinant (norm `F₉^× → F₃^×`), which removes
every SL-sign obstruction of the pure regular-unipotent route.

`RFactZ A c0 r0`: `A = B * E`, `B` and `E⁻¹` in `ClsZ`, `c0 ∉ im (B - 1)`, and `r0` does not vanish on
the line `ker (E - 1)`.  (Numerics, python `z3.py`, `z4.py`: for `n = 3` this holds for every `A ∈ SL₃(F₃)`
with `rank (A-1) ≠ 1` and `rank (A+1) ≠ 1`, all `c0, r0 ≠ 0`, the only failures being transvections and the
single class `diag(1,-1,-1)`; for `n = 4` it holds for all sampled classes incl. `-transvection` and `A = 1`.)
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial

variable {K : Type*} [Field K]

@[expose] def ClsZ {m : ℕ} (B : Matrix (Fin m) (Fin m) K) : Prop :=
  B.charpoly = (X - 1) ^ (m - 2) * (X ^ 2 + 1) ∧ ∃ v, CFSG.LeanEval.Ore.IsCyclicVec B v

@[expose] def RFactZ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c0 r0 : Fin n → K) : Prop :=
  ∃ B E : Matrix (Fin n) (Fin n) K, ClsZ B ∧ ClsZ E⁻¹ ∧ A = B * E ∧
    c0 ∉ LinearMap.range (B - 1).mulVecLin ∧
    ∃ f : Fin n → K, f ≠ 0 ∧ (E - 1) *ᵥ f = 0 ∧ r0 ⬝ᵥ f ≠ 0

/-- hypothesis of the induction (`SL`, not `rank 1` at `±1`, and `≠ ±1` above dimension 3; `-1` is excluded
because `B*E = -1` forces `E⁻¹ = -B`, of charpoly `(X+1)^{n-2}(X²+1)`) -/
@[expose] def GoodZ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.det = 1 ∧ (A - 1).rank ≠ 1 ∧ (A + 1).rank ≠ 1 ∧ (3 < n → A ≠ 1) ∧ (3 < n → A ≠ -1)

end CFSG.LeanEval.Ore.F3
