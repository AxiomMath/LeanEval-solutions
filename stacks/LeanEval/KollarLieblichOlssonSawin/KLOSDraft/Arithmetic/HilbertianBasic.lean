module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.RingEquiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Finite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.MvPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.FiniteOverRatFunc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Main

set_option maxSynthPendingDepth 3

/-!
# Permanence properties of Hilbertian fields

* `IsHilbertian.of_ringEquiv`: invariance under field isomorphisms;
* `IsHilbertian.of_finite`: a finite (separable) extension of a Hilbertian field is Hilbertian
  ([FJ08, Cor. 12.2.3]);
* `isHilbertian_rat`: `ℚ` is Hilbertian (Hilbert 1892; [FJ08, Thm. 13.4.2] or
  [Serre, *Topics in Galois Theory*, §3.4]);
* `isHilbertian_ratFunc_of_isHilbertian` (HilbertRatFunc/Main.lean): `K(t)` is Hilbertian for Hilbertian `K` of char 0 ([FJ08, Thm. 13.4.2],
  [Lang, *Fundamentals of Diophantine Geometry*, Ch. 9]);
* `exists_finite_fractionRing_mvPolynomial`: a field finitely generated over `ℚ` is finite over
  a subfield isomorphic to `ℚ(t₁, …, tₙ)`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem IsHilbertian.of_ringEquiv {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    (h : IsHilbertian k) : IsHilbertian k' :=
  isHilbertian_of_ringEquiv e h

theorem IsHilbertian.of_finite {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K] (h : IsHilbertian k) : IsHilbertian K :=
  isHilbertian_of_finite h

theorem isHilbertian_rat : IsHilbertian ℚ :=
  isHilbertian_rat_aux

namespace Pending

/-- To be replaced by the version from `KLOSDraft/Arithmetic/HilbertRatFunc/`. -/
theorem isHilbertian_ratFunc_of_isHilbertian (K : Type*) [Field K] [CharZero K]
    (h : IsHilbertian K) : IsHilbertian (RatFunc K) :=
  KLOS.isHilbertian_ratFunc_of_isHilbertian K h

end Pending

/-- `ℚ(t₁, …, tₙ)` is Hilbertian (induction on `n` via `isHilbertian_ratFunc`). -/
theorem isHilbertian_fractionRing_mvPolynomial (n : ℕ) :
    IsHilbertian (FractionRing (MvPolynomial (Fin n) ℚ)) :=
  isHilbertian_fractionRing_mvPolynomial_of isHilbertian_rat (fun K _ _ h => Pending.isHilbertian_ratFunc_of_isHilbertian K h) n

/-- A field finitely generated over `ℚ` is a finite extension of a subfield isomorphic to
`ℚ(t₁, …, tₙ)` (a transcendence basis is finite). -/
theorem exists_finite_fractionRing_mvPolynomial (k : Type*) [Field k] [CharZero k]
    (h : Algebra.EssFiniteType ℚ k) :
    ∃ (n : ℕ) (F : Subfield k), Nonempty (F ≃+* FractionRing (MvPolynomial (Fin n) ℚ)) ∧
      Module.Finite F k :=
  exists_finite_fractionRing_mvPolynomial_aux ℚ k h

end KLOS

end
