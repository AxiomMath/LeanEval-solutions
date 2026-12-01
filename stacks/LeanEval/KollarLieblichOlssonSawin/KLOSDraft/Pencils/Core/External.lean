module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Principal

set_option maxSynthPendingDepth 3

/-!
# External facts used by the cluster P-core

These are standard facts of intersection theory and scheme theory. They are *not* part of the
chapter-6 mathematics; they should be provided from Stacks/Mathlib (the Stacks cluster has
`Stacks.Chow` rational-equivalence invariance of degrees, `intersectionNumber_pos`
(Stacks 0BEV), and ampleness).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **X-I1 (degree of a principal divisor is zero).** For `X` proper of dimension `d + 1` over `k`
with an invertible `L`, `∑_y ord_y(g) · deg_L(D_y) = 0` for every nonzero rational function `g`
(the sum has finite support). Provider: Stacks Chow groups (rational equivalence preserves the
degree `(L^d · -)` on `d`-cycles; `Stacks.Chow` `intersectionNumber`/`chowDegree` files). -/
theorem sum_ord_mul_degree_eq_zero (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (g : X.functionField) :
    ∑ᶠ y : CodimOne X, X.ord g y.1 * degree k f d L y = 0 :=
  DegFacts.sum_ord_mul_degree_eq_zero' hX d hdX L g

/-- **X-I2 (positivity, Stacks 0BEV).** Prime divisors have positive degree for ample `L`. -/
theorem degree_pos (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (y : CodimOne X) : 0 < degree k f d L y :=
  DegFacts.degree_pos' hX d hdX L hL y

/-- **X-A1.** A scheme projective over a field carries an ample invertible sheaf. -/
theorem exists_isAmple (hX : NPVar X k f) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L :=
  DegFacts.exists_isAmple' hX

end KLOS

end
