module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Basic

set_option maxSynthPendingDepth 3

/-!
# The Popa–Zagier coefficient functions

Popa–Zagier (arXiv:1711.00327, §4) define `T̃ = -E + H + X - SXS + Y - U²YU + Z - U²ZU`
(eq. (12)) and simplify it to `T̃ = T₁ - T₂ - T₃ - T₄` (eq. (13), Lemma 5(b)). Here all of these
are *functions* `Mat2 → ℚ` of the entries `(a, b, c, d)` of `M = [[a, b], [c, d]]`, defined on
matrices with representative normalised by `c > 0` or `c = 0 < a` (the regions force this).
The coefficient of a region `⟨inequalities⟩` is `1` in the interior, `1/2` if exactly one
inequality of the first line is an equality, and `1/4`, `1/3`, `1/6` if two are (independent,
overlapping, nested), exactly as in the paper.

All identities between these functions are pointwise identities on `ℤ⁴` (checked numerically
on boxes of radius `≤ 6`, without any determinant hypothesis).
-/

@[expose] public section

namespace RamanujanPetersson

/-- weight of a region whose first line is a chain of two inequalities `A ≤ B ≤ C`
(`e₁ : A = B`, `e₂ : B = C`), `w` the weight if both are equalities. -/
def wt2 (e₁ e₂ : Prop) [Decidable e₁] [Decidable e₂] (w : ℚ) : ℚ :=
  if e₁ ∧ e₂ then w else if e₁ ∨ e₂ then 1 / 2 else 1

/-- weight of a region with three first-line inequalities `e₁ e₂ e₃` of which `(e₁, e₃)` are
independent (`1/4`) and `(e₁,e₂)`, `(e₂,e₃)` nested (`1/6`). -/
def wt3 (e₁ e₂ e₃ : Prop) [Decidable e₁] [Decidable e₂] [Decidable e₃] : ℚ :=
  if e₁ ∧ e₃ then 1 / 4 else if (e₁ ∧ e₂) ∨ (e₂ ∧ e₃) then 1 / 6
  else if e₁ ∨ e₂ ∨ e₃ then 1 / 2 else 1

/-- `E`: elliptic matrices with fixed point in `F`:
`⟨0 ≤ a-d ≤ -b; a-d ≤ c | b < 0 < c⟩`. -/
def pzE (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ a - d ≤ c then
    (if a - d = -b ∧ a - d = c then 1 / 3
      else if 0 = a - d ∨ a - d = -b ∨ a - d = c then 1 / 2 else 1)
  else 0

/-- `H`: `⟨a-d ≤ -b ≤ c | c = 0 < a⟩` (split hyperbolic upper triangular, and scalar). -/
def pzH (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if c = 0 ∧ 0 < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `X = ⟨0 ≤ a-d; -b ≤ c | b < 0 < d⟩`. -/
def pzX (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < d ∧ 0 ≤ a - d ∧ -b ≤ c then wt2 (0 = a - d) (-b = c) (1 / 4) else 0

/-- `Y = ⟨a-d ≤ -b ≤ c | 0 < c < a⟩`. -/
def pzY (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `Z = ⟨a-d ≤ c ≤ -b | 0 < a; 0 < c⟩`. -/
def pzZ (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < a ∧ 0 < c ∧ a - d ≤ c ∧ c ≤ -b then wt2 (a - d = c) (c = -b) (1 / 6) else 0

/-- `T₁ = ⟨a-d ≤ -b ≤ c | 0 ≤ c < a⟩`. -/
def pzT1 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 ≤ c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `T₂ = ⟨-b ≤ a-d ≤ c | b < d ≤ 0⟩`. -/
def pzT2 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < d ∧ d ≤ 0 ∧ -b ≤ a - d ∧ a - d ≤ c then wt2 (-b = a - d) (a - d = c) (1 / 6) else 0

/-- `T₃ = ⟨0 ≤ a-d ≤ c ≤ -b | a ≤ 0 < c⟩`. -/
def pzT3 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if a ≤ 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ c ≤ -b then wt3 (0 = a - d) (a - d = c) (c = -b)
  else 0

/-- `T₄ = ⟨0 ≤ a-d ≤ -b ≤ c | d ≤ 0 < -b⟩`. -/
def pzT4 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c then wt3 (0 = a - d) (a - d = -b) (-b = c)
  else 0

/-- Popa–Zagier's `T̃ = T₁ - T₂ - T₃ - T₄` (eq. (13)) as a coefficient function. -/
def pzFun (M : Mat2) : ℚ := pzT1 M - pzT2 M - pzT3 M - pzT4 M

/-- symmetrisation `f(M) + f(-M)` (the coefficient of `±M` in the image in `ℚ[M₂(ℤ)/±1]`). -/
def pzHat (f : Mat2 → ℚ) (M : Mat2) : ℚ := f M + f (-M)

/-- `S⁻¹ = adj S`, `U⁻¹ = adj U`: left/right translation of a coefficient function. -/
abbrev matSinv : Mat2 := Matrix.adjugate matS
abbrev matUinv : Mat2 := Matrix.adjugate matU

end RamanujanPetersson
