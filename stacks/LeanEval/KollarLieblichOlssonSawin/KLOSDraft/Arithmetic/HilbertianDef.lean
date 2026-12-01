module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Hilbertian fields: the definition (book 7.5.7)

`KLOS.IsHilbertian k` (Fried–Jarden, *Field Arithmetic*, §12.1; book Def. 7.5.7): for every
polynomial `f(T, X) ∈ k[T][X]` of positive degree in `X`, irreducible and separable over `k(T)`,
there are infinitely many `a ∈ k` such that `f(a, X)` is irreducible in `k[X]`.
Here `f : (Polynomial k)[X]` has outer variable `X` and coefficients in `k[T]`;
`f.map (Polynomial.evalRingHom a)` is `f(a, X)`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

/-- A field is Hilbertian if every separable irreducible `f(T, X)` of positive `X`-degree has
infinitely many irreducible specializations `f(a, X)`. -/
def IsHilbertian (k : Type*) [Field k] : Prop :=
  ∀ f : (Polynomial k)[X], Irreducible f → 0 < f.natDegree →
    (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable →
    {a : k | Irreducible (f.map (Polynomial.evalRingHom a))}.Infinite

end KLOS

end
