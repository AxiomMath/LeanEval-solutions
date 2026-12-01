module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Pencils spanned by two sections (definitions for the leaves of book 6.4.7)

For `E` a divisor and `s, t ∈ L(E)` (functions with `div + E ≥ 0`):

* `pairField s t = k(t/s) ⊂ K(X)`: the function field of the pencil `⟨s, t⟩ ⊂ |E|`;
* `pairBase E s t = Supp(div s + E) ∩ Supp(div t + E)`: the base locus `Z(s) ∩ Z(t)`
  (`Z(s) = Supp (div s + E)` is the zero locus of the section `s` of `𝒪(E)`, `SheafModel.support_eq`);
* `IsPair E s t`: `s, t` linearly independent, no common component of `div s + E`, `div t + E`
  (mobile), and `k(t/s)` algebraically closed in `K(X)` (non-composite).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  [Algebra k X.functionField]

/-- `k(t/s) ⊂ K(X)`. -/
def pairField (s t : X.functionField) : IntermediateField k X.functionField :=
  IntermediateField.adjoin k {t / s}

/-- `Z(s) ∩ Z(t)` as a subset of `X`, for `s, t ∈ L(E)`. -/
def pairBase (E : Div X) (s t : X.functionField) : Set X :=
  (divisorOf s + E).supp ∩ (divisorOf t + E).supp

variable (k) in
/-- `s, t ∈ L(E)` span a non-composite pencil without fixed component. -/
structure IsPair (E : Div X) (s t : X.functionField) : Prop where
  mem_s : s ∈ L k E
  mem_t : t ∈ L k E
  li : LinearIndependent k ![s, t]
  mobile : ∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y)
  relClosed : ∀ a : X.functionField, IsAlgebraic (pairField (k := k) s t) a →
    a ∈ pairField (k := k) s t

end KLOS.HP647

end
