module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms
public import StacksFrontier.RingTheory.HilbertFunction

set_option maxSynthPendingDepth 3

/-!
# Definitions: graded pieces of `K[x]/I`, `IsHilbDeg`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

/-- The degree-`n` part of `K[x]/I`. -/
def quotPiece {K : Type u} [Field K] (I : Ideal (Poly m K)) (n : ℕ) :
    Submodule K (Poly m K ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap (Vt m n K)

/-- `Proj K[x]/I` has dimension `d` and degree `δ ≥ 1`: for `n ≫ 0`, `dim_K (K[x]/I)_n = p(n)` with
`p ∈ ℚ[T]` of degree exactly `d` and `d! · coeff_d p = δ`. -/
def IsHilbDeg {K : Type u} [Field K] (I : Ideal (Poly m K)) (d δ : ℕ) : Prop :=
  ∃ p : Polynomial ℚ, p.natDegree = d ∧ 0 < p.coeff d ∧ p.coeff d * (d.factorial : ℚ) = δ ∧
    ∀ᶠ n : ℕ in Filter.atTop, (Module.finrank K (quotPiece I n) : ℚ) = p.eval (n : ℚ)

/-- The Hilbert function `n ↦ dim_K (K[x]/I)_n`. -/
def hilbFn {K : Type u} [Field K] (I : Ideal (Poly m K)) (n : ℕ) : ℕ :=
  Module.finrank K (quotPiece I n)

/-- `I` is a homogeneous ideal of `K[x]`. -/
abbrev IsHom {K : Type u} [Field K] (I : Ideal (Poly m K)) : Prop :=
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)

instance {K : Type u} [Field K] (I : Ideal (Poly m K)) (n : ℕ) :
    FiniteDimensional K (quotPiece I n) :=
  Module.Finite.map _ _

/-- `dim_K (K[x]/I)_n` is the Stacks Hilbert function `dim S_n - dim I_n` (credit:
`IntersectionTheoryDraft/Ch01/HilbertPolynomial.lean`, `finrank_homogeneousCoordinateRingGrading`). -/
theorem hilbFn_eq_hilbertFunction {K : Type u} [Field K] (I : Ideal (Poly m K)) (n : ℕ) :
    hilbFn I n = Stacks.HilbertFunction.PolynomialQuotient.hilbertFunction I n := by
  set St := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K n
  set φ : St →ₗ[K] (Poly m K ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ St.subtype
  have hrange : LinearMap.range φ = quotPiece I n := by
    rw [quotPiece, LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker φ = Submodule.comap St.subtype
      (Stacks.HilbertFunction.PolynomialQuotient.gradedPieceI I n) := by
    ext b
    simp [φ, Stacks.HilbertFunction.PolynomialQuotient.gradedPieceI,
      Ideal.Quotient.eq_zero_iff_mem, St]
    exact fun _ ↦ b.2
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker] at h1
  have h2 : Module.finrank K (Submodule.comap St.subtype
      (Stacks.HilbertFunction.PolynomialQuotient.gradedPieceI I n)) =
      Module.finrank K (Stacks.HilbertFunction.PolynomialQuotient.gradedPieceI I n) :=
    (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  rw [h2] at h1
  unfold hilbFn Stacks.HilbertFunction.PolynomialQuotient.hilbertFunction
  change _ = Module.finrank K St - _
  omega

end KLOS.Chow.N1.Calc.Emb

end
