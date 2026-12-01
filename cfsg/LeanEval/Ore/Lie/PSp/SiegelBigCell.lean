module

public import CFSG.Open.StatedDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Siegel big cell for `Sp_{2n}(K)`, small fields (input (a) of `ore_PSp_smallField`)

`low(C) · Lev(A) · up(B)` with `C, B` symmetric; `A` is the compression of `g` to a Lagrangian `E` along a
transversal Lagrangian `F`.  Numerics (`numerics/psp-bigcell/sp2.py`): for `g` non-central (and, for `q = 2`, not
a transvection) some `Sp`-conjugate of `g` or of `-g` has an invertible `E`-block `A` with `det A = 1`,
non-scalar and not a transvection — tested for `(q,n) ∈ {(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(2,3),(2,4)}`,
random `g`, transvections, products of 2 transvections.  The condition `det A = 1` and the sign are essential:
for `g` a transvection every compression is `1 + rank ≤ 1`, so a good `A` is only possible for `-g`
(and then needs `det A = (-1)^n`).  Also `A = L·U` (unitriangular product) when `g ~ u⁻u` (`sp_gauss`), so the
only bad cases of the Borel Gauss form are `A = 1` and `A` a transvection.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `[[1,0],[C,1]]` -/
@[expose] def spLow (C : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 1 0 C 1

/-- `[[1,B],[0,1]]` -/
@[expose] def spUp (B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 1 B 0 1

/-- Siegel Levi `[[A,0],[0,A^{-T}]]` -/
@[expose] noncomputable def spLev (A : GL (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks (A : Matrix (Fin n) (Fin n) K) 0 0 ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ

/-- `A` can be fed to `glf_siegel` (glcore, `Lie/GLFactor/Statements.lean`): non-scalar; not a transvection
at `(q,n) ∈ {(2,3),(2,4),(2,5),(3,3)}` (glcore has no non-irreducible Siegel-regular `f` there); and for
`q = 3` not `-transvection` (`rank (A+1) = 1`; not handled by glcore yet). -/
@[expose] def SiegelServable (n : ℕ) (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ c : K, A ≠ c • 1) ∧
  ((Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3) →
    ¬ ∃ u v : Fin n → K, vecMulVec u v = A - 1) ∧
  (Nat.card K = 3 → ¬ ∃ u v : Fin n → K, vecMulVec u v = A + 1)

/-- the conclusion of `sp_siegel_bigcell` -/
@[expose] def SiegelCell (n : ℕ) (K : Type) [Field K] [Finite K] (g : GL (Fin n ⊕ Fin n) K) : Prop :=
  ∃ k ∈ StatedSp n K, ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∃ (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K),
      Cᵀ = C ∧ Bᵀ = B ∧ (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
      SiegelServable n K (A : Matrix (Fin n) (Fin n) K) ∧
      ((k * g * k⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        ε • (spLow C * spLev A * spUp B)

end CFSG.LeanEval.Ore
