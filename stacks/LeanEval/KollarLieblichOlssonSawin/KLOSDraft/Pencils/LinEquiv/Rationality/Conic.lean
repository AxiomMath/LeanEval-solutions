module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.GeomRationalDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Main

set_option maxSynthPendingDepth 3

/-!
# Pure field theory part of book 6.1.12: geometric rationality and conics

`IsGeomRational F`: after base change to an algebraically closed field `E ⊇ k`, the function field
`F` becomes purely transcendental (`Frac (E ⊗ F) ≅ E(s)`); i.e. the parameter curve has genus `0`.
The statement `isConic_of_isGeomRational` is the classical "a genus-0 function field over a field of
characteristic zero is the function field of a conic `a x² + b y² = 1`" (Brauer–Severi / quaternion
algebras / Riemann–Roch for genus 0); it is *not* in Mathlib and is a project of its own.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS

/-- **Genus 0 ⇒ conic** (char 0). If `F ⊂ K` is of transcendence degree one over `k` of characteristic
zero, `k` algebraically closed in `F` and `F` geometrically rational, then `F = k(x, y)` with
`a x² + b y² = 1`, `a b ≠ 0`, `x` transcendental. Needed: Galois descent of `ℙ¹` (forms of `ℙ¹` are
conics). -/
theorem isConic_of_isGeomRational {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    [CharZero k] (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    (hrat : IsGeomRational.{u, v, w} F) :
    ∃ (a b : k) (x y : K), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
      F = IntermediateField.adjoin k {x, y} := by
  obtain ⟨E, _, _, _, hdom, ⟨e⟩⟩ := hrat
  exact Conic.conic_of_geom_data F h1 halg e

end KLOS

end
