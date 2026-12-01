module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianBasic

set_option maxSynthPendingDepth 3

/-!
# Hilbertian fields (book 7.5.7, 7.5.8)

`KLOS.IsHilbertian k` (Fried–Jarden, *Field Arithmetic*, §12.1; book Def. 7.5.7): for every
polynomial `f(T, X) ∈ k[T][X]` of positive degree in `X`, irreducible and separable over `k(T)`,
there are infinitely many `a ∈ k` such that `f(a, X)` is irreducible in `k[X]`.

Here a polynomial `f : (Polynomial k)[X]` has outer variable `X` and coefficients in `k[T]`;
`f.map (Polynomial.evalRingHom a)` is `f(a, X)`.

Main result (Hilbert's irreducibility theorem, book 7.5.8): every field finitely generated over
`ℚ` (`Algebra.EssFiniteType ℚ k`) is Hilbertian.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

/-- **Hilbert's irreducibility theorem** (book 7.5.8; [FJ08, Thm. 13.4.2, Prop. 12.3.3,
Cor. 12.2.3]): a field finitely generated over `ℚ` is Hilbertian. -/
theorem isHilbertian_of_essFiniteType (k : Type*) [Field k] [CharZero k]
    (h : Algebra.EssFiniteType ℚ k) : IsHilbertian k := by
  obtain ⟨n, F, ⟨e⟩, hfin⟩ := exists_finite_fractionRing_mvPolynomial k h
  have hF : IsHilbertian F :=
    IsHilbertian.of_ringEquiv e.symm (isHilbertian_fractionRing_mvPolynomial n)
  haveI : Algebra.IsAlgebraic F k := Algebra.IsAlgebraic.of_finite F k
  haveI : Algebra.IsSeparable F k := inferInstance
  exact IsHilbertian.of_finite hF

end KLOS

end
