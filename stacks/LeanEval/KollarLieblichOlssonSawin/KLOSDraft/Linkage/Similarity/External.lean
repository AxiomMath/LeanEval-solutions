module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Main
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

set_option maxSynthPendingDepth 3

/-!
# External inputs of cluster L-sim

Statements whose proofs belong to other clusters / the literature:

* **Néron's specialization theorem** (book 8.4.5, [Ner52, Thm 6]): see the note at the end; use
  `KLOS.Neron.neron_specialization` (`KLOSDraft/Arithmetic/Neron/Main.lean`).
* **Néron's specialization theorem** (book 8.4.5): now `KLOS.Neron.neron_specialization` in
  `KLOSDraft/Arithmetic/Neron/Main.lean` (imported here).
* **Bertini, irreducibility and normality of general complete intersections** (book
  10.1.2–10.1.5, 10.1.14–10.1.16; cluster `Bertini/`), **Lefschetz for class groups** (10.2.5,
  `Cl(X) ↪ Cl(Z)` for general ample complete intersections of dimension `≥ 2`; cluster `Picard/`),
  the Hodge index theorem and the non-`ℚ`-Cartier centres are used *inside* the proofs of
  `exists_generic_ci_detects` / `exists_generic_curves_detect` / `exists_ample_prime_with_prescribed_restriction`
  (Recog/Detect files); they are not restated here because the current API has no restriction map
  `Cl(X) → Cl(Z)` for subvarieties `Z ⊄ X^reg`. B-lead: reconcile with the Bertini/Picard clusters.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite KLOS.LeanEvalDefs

universe u

namespace KLOS

/-! ### Néron's specialization theorem

The earlier statement of Néron's theorem that stood here (injectivity of `Pic(T) → Pic(T_u)` for
*every* smooth projective `T → U ⊂ ℙ¹_k`) was **false**: for `U = ℙ¹_k`, `T = ℙ¹ × C`, `L = pr₁^*𝒪(1)`
the class `L` is non-torsion but trivial on every fibre, geometrically disconnected fibres give
further counterexamples, and injectivity (rather than injectivity modulo torsion) can fail when
`Pic U ≠ 0`.  It was unused.  The correct form (`U ⊊ ℙ¹`, geometrically connected fibres, kernel of
`Pic(T) → Pic(T_u)` torsion for infinitely many `k`-points `u`) is
`KLOS.Neron.neron_specialization` in `KLOSDraft/Arithmetic/Neron/Main.lean`, to be used directly.
-/
-- B-recon: the former local statement `KLOS.neron_specialization` (injectivity of `Pic(T) → Pic(T_u)`
-- for `U ⊆ ℙ¹` open, with no properness / nonemptiness / connected-fibres hypotheses) was unused and
-- false for `U = ℙ¹`, `T = ℙ¹ × C` (book Gap G13).  Use `KLOS.Neron.neron_specialization`
-- (`Arithmetic/Neron/Main.lean`, torsion form, hypotheses `Setting k U T j π`).

end KLOS

end
