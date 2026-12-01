module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor

set_option maxSynthPendingDepth 3

/-!
# Shared divisor API for the linear-equivalence half (B)

All notions are phrased with `KLOS.Div X = CodimOne X → ℤ` and Mathlib's `Scheme.ord`, without
sheaves, so that they can be used uniformly in chapters 6, 8, 10:

* `Div.supp D`: the support `⋃_{D(y) ≠ 0} closure {y}`;
* `divisorOf f`: `div f`, `y ↦ ord_y f`;
* `IsCartierAt D x`, `IsQCartier D`: local principality (near `x` = on all codimension-one points
  generalizing `x`);
* `IsAmpleDiv D`: `D` is an ample `ℚ`-Cartier divisor (every point lies in an affine
  `X ∖ Supp(div f + nD)` with `div f + nD ≥ 0`, `n ≥ 1`; cf. Stacks 01PS for `𝒪(nD)`);
* `LinSimilar D₁ D₂` (`~s`, book 6.1.9/8.5.1), `LinSimilarAmple` (`~sa`, book 8.1.1);
* `primeDiv x`: the prime divisor `1·[closure {x}]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- The prime divisor `[closure {x}]`. -/
def primeDiv (x : CodimOne X) : Div X := Pi.single x 1

/-- The support of a divisor: the union of the closures of the codimension-one points where it
is nonzero. -/
def Div.supp (D : Div X) : Set X := ⋃ y ∈ Function.support D, closure {y.1}

/-- A divisor with finitely many nonzero coefficients. -/
def Div.IsFin (D : Div X) : Prop := (Function.support D).Finite

/-- A reduced effective divisor, given by its (finite) set of components. -/
def Div.ofSet (S : Set (CodimOne X)) : Div X := fun y => if y ∈ S then 1 else 0

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The divisor of a rational function. -/
def divisorOf (f : X.functionField) : Div X := fun y => X.ord f y.1

/-- `D` is Cartier at `x`: it is principal on `Spec 𝒪_{X,x}`, i.e. on the codimension-one points
generalizing `x`. -/
def IsCartierAt (D : Div X) (x : X) : Prop :=
  ∃ f : X.functionField, f ≠ 0 ∧ ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord f y.1 = D y

/-- `D` is `ℚ`-Cartier: some positive multiple is Cartier everywhere. -/
def IsQCartier (D : Div X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ x : X, IsCartierAt (m • D) x

/-- `D` is an ample `ℚ`-Cartier divisor: every point has an affine neighbourhood of the form
`X ∖ Supp(div f + n D)` with `div f + n D ≥ 0`, `n ≥ 1`. -/
def IsAmpleDiv (D : Div X) : Prop :=
  ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ f : X.functionField, f ≠ 0 ∧ 0 ≤ divisorOf f + n • D ∧
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ (U : Set X) = (Div.supp (divisorOf f + n • D))ᶜ

/-- Linear similarity `D₁ ~s D₂` (book 6.1.9): `m₁ D₁ ~ m₂ D₂` for nonzero integers. -/
def LinSimilar (D₁ D₂ : Div X) : Prop :=
  ∃ m₁ m₂ : ℤ, m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ LinEquiv X (m₁ • D₁) (m₂ • D₂)

/-- `D₁ ~sa D₂` (book 8.1.1): both ample `ℚ`-Cartier and linearly similar. -/
def LinSimilarAmple (D₁ D₂ : Div X) : Prop :=
  IsAmpleDiv D₁ ∧ IsAmpleDiv D₂ ∧ LinSimilar D₁ D₂

end KLOS

end
