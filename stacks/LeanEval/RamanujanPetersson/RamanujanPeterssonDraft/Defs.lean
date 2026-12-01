module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.GaloisField

set_option maxSynthPendingDepth 3

/-!
# Basic definitions for the proof of the Ramanujan–Petersson bound

* `RamanujanPetersson.tau`: the `n`-th `q`-coefficient of `ModularForm.discriminant`
  (definitionally LeanEval's `τ`).
* `RamanujanPetersson.symTrace k a q`: the trace of `Sym^k` of a `2 × 2` matrix with trace `a`
  and determinant `q`, i.e. `∑_{i=0}^k αⁱ β^(k-i)` for `α + β = a`, `α β = q`.
* `RamanujanPetersson.traceFrob W = #F + 1 - #W(F)` for a Weierstrass curve over a finite field.
* `RamanujanPetersson.ellSum F g`: the sum of `g W` over all elliptic Weierstrass curves
  `W = [a₁, a₂, a₃, a₄, a₆]` over the finite field `F`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane

/-- The Ramanujan τ-function, as in LeanEval. -/
def tau (n : ℕ) : ℂ := (qExpansion 1 discriminant).coeff n

/-- `symTrace k a q = ∑_{i=0}^k αⁱ β^(k-i)` where `α + β = a`, `α β = q`: `h₀ = 1`, `h₁ = a`,
`h_{k+2} = a h_{k+1} - q h_k`. -/
def symTrace : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTrace (k + 1) a q - q * symTrace k a q

/-- The trace of Frobenius `a_W = #F + 1 - #W(F)` of a Weierstrass curve over a finite field
(`#W(F)` counts the point at infinity). -/
def traceFrob {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) : ℤ :=
  (Fintype.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)

/-- The Weierstrass curve with coefficients `a = (a₁, a₂, a₃, a₄, a₆)`. -/
def weierstrassOfCoeffs {F : Type*} (a : Fin 5 → F) : WeierstrassCurve F :=
  ⟨a 0, a 1, a 2, a 3, a 4⟩

/-- The sum of `g W` over all elliptic Weierstrass curves `W` over the finite field `F`
(all coefficient vectors with `Δ ≠ 0`). -/
def ellSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] {M : Type*} [AddCommMonoid M]
    (g : WeierstrassCurve F → M) : M :=
  ∑ a : Fin 5 → F with (weierstrassOfCoeffs a).Δ ≠ 0, g (weierstrassOfCoeffs a)

/-- The `j`-invariant `c₄³ / Δ` of a Weierstrass curve over a field (`0` if `Δ = 0`); it is
`W.j` when `W` is elliptic. -/
def jOf {F : Type*} [Field F] (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

/-- `GaloisField p n` is a finite type (via `Finite`). -/
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- Decidable equality on `GaloisField p n` (classical). -/
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _

/-- The order `(q - 1) q³` of the group of variable changes over a field with `q` elements. -/
def variableChangeCard (q : ℕ) : ℕ := (q - 1) * q ^ 3

end RamanujanPetersson
