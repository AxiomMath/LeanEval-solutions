module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Valuation

set_option maxSynthPendingDepth 3

/-!
# Normalized places of a function field of one variable (intrinsic language)

For a field `F ⊇ k` we speak of *normalized places* `NPlace k w`: ℤ-valued order functions
`w : F → ℤ` (`IsOrd k w`, trivial on `k`, arbitrary junk value at `0`) taking the value `1` on some
nonzero element. A normalized place is determined by its valuation ring `rset w`
(`eq_of_rset_eq`). Divisors are finitely supported functions on the functions `F → ℤ`
(only their values on normalized places matter); `resDeg k w` is the residue degree.

This file contains the vocabulary only; the standard facts on such places live in `ConicDict`.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F]

/-- A normalized place of `F/k`: an order function with a uniformizer, normalized to be `0` at
`0` (so that it is determined by its valuation ring). -/
def NPlace (w : F → ℤ) : Prop := IsOrd k w ∧ w 0 = 0 ∧ ∃ p : F, p ≠ 0 ∧ w p = 1

/-- The valuation ring `{g | g = 0 ∨ 0 ≤ w g}`, as a set. -/
def rset (w : F → ℤ) : Set F := {g | g = 0 ∨ 0 ≤ w g}

variable {k}

/-- The valuation ring of an order function, as a `k`-subalgebra. -/
def rsub {w : F → ℤ} (hw : IsOrd k w) : Subalgebra k F where
  carrier := rset w
  mul_mem' := fun {x y} hx hy => Nn.mul hw hx hy
  add_mem' := fun {x y} hx hy => Nn.add hw hx hy
  algebraMap_mem' := fun c => Nn.alg hw c
  one_mem' := by
    right; rw [hw.one]
  zero_mem' := Or.inl rfl

/-- The maximal ideal of `rsub`. -/
def msub {w : F → ℤ} (hw : IsOrd k w) : Ideal (rsub hw) where
  carrier := {g | (g : F) = 0 ∨ 0 < w g}
  add_mem' := by
    intro x y hx hy
    show ((x + y : rsub hw) : F) = 0 ∨ 0 < w ((x + y : rsub hw) : F)
    push_cast
    by_cases hxy : (x : F) + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact absurd (by rw [hx, hy, add_zero]) hxy
      · rw [hx, zero_add] at hxy ⊢; exact hy
    · rcases hy with hy | hy
      · rw [hy, add_zero] at hxy ⊢; exact hx
      · by_cases hx0 : (x : F) = 0
        · rw [hx0, zero_add]; rw [hx0, zero_add] at hxy; exact hy
        by_cases hy0 : (y : F) = 0
        · rw [hy0, add_zero]; exact hx
        exact lt_of_lt_of_le (lt_min hx hy) (hw.add hx0 hy0 hxy)
  zero_mem' := Or.inl rfl
  smul_mem' := by
    intro c x hx
    show ((c • x : rsub hw) : F) = 0 ∨ 0 < w ((c • x : rsub hw) : F)
    simp only [smul_eq_mul, Subalgebra.coe_mul]
    by_cases h0 : (c : F) * x = 0
    · exact Or.inl h0
    right
    have hc0 : (c : F) ≠ 0 := left_ne_zero_of_mul h0
    have hx0 : (x : F) ≠ 0 := right_ne_zero_of_mul h0
    have hcn : 0 ≤ w (c : F) := c.2.resolve_left hc0
    have hxp : 0 < w (x : F) := hx.resolve_left hx0
    rw [hw.mul hc0 hx0]; omega

open Classical in
/-- Residue degree `[R/𝔪 : k]` of an order function. -/
def resDeg (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F] (w : F → ℤ) : ℕ :=
  if h : IsOrd k w then Module.finrank k (rsub h ⧸ msub h) else 0

/-- Divisors: finitely supported `ℤ`-valued functions on (normalized places among) `F → ℤ`. -/
abbrev Dv (F : Type v) := (F → ℤ) →₀ ℤ

/-- Degree of a divisor. -/
def Dv.deg (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F] (D : Dv F) : ℤ :=
  D.sum fun w n => n * (resDeg k w : ℤ)

/-- The Riemann–Roch space `L(D) = {g | div g + D ≥ 0}` (as a set). -/
def Lset (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F] (D : Dv F) : Set F :=
  {g | g = 0 ∨ ∀ w : F → ℤ, NPlace k w → 0 ≤ w g + D w}

/-- `F = k(x, y)` with `a x² + b y² = 1`: the function field of a smooth conic. -/
def IsConicField (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ (a b : k) (x y : F), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
    algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1 ∧
    IntermediateField.adjoin k {x, y} = ⊤

end KLOS.ConicExt

end
