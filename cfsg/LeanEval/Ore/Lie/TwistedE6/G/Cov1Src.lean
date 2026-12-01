module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# ²E₆(3), node 1: the `SL₂(F₃)` parts `(c₁, d₁)` of the pure-`A₁` core sources

`cov1C i`, `cov1D i` (`i : Fin 7`, classes `1, -1, 4a, 3a, 3b, 6a, 6b` of `ℓ₁ ∈ SL₂(3)`): the Levi sources are
`c₀ = Π(c₁, c₃)`, `d₀ = Π(d₁, c₃⁻¹)`, with `d₁` conjugate to `c₁⁻¹` under `GL₂(3)` and `ℓ₁ ~ c₁ d₁`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open scoped MatrixGroups

/-- an `SL₂(ZMod 3)` element from its four entries -/
@[expose] def mk2 (a b c d : ZMod 3) (h : a * d - b * c = 1 := by decide) : SL(2, ZMod 3) :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

/-- the sources `c₁` -/
@[expose] def cov1C : Fin 7 → SL(2, ZMod 3)
  | 0 => mk2 0 1 2 0
  | 1 => mk2 0 1 2 0
  | 2 => mk2 0 1 2 1
  | 3 => mk2 2 1 0 2
  | 4 => mk2 2 2 0 2
  | 5 => mk2 0 1 2 1
  | 6 => mk2 0 2 1 1

/-- the partners `d₁` -/
@[expose] def cov1D : Fin 7 → SL(2, ZMod 3)
  | 0 => (mk2 0 1 2 0)⁻¹
  | 1 => mk2 0 1 2 0
  | 2 => mk2 2 2 0 2
  | 3 => mk2 2 1 0 2
  | 4 => mk2 2 2 0 2
  | 5 => mk2 2 0 2 2
  | 6 => mk2 2 0 1 2

/-- transport along a ring hom `f : ZMod 3 →+* F` -/
abbrev cov1F {F : Type*} [Field F] (f : ZMod 3 →+* F) (X : SL(2, ZMod 3)) : SL(2, F) :=
  Matrix.SpecialLinearGroup.map f X

end CFSG.LeanEval.Ore.TwistedE6Core
