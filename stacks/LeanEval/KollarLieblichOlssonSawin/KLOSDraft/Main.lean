module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Main

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The main theorem (KLOS, Theorem 1.4.3), in the project's namespace

Assembled from the two halves of the book:
* `KLOS.exists_iso_of_preservesPrincipal` (Theorem 1.5.1, infinite fields): a homeomorphism
  preserving linear equivalence of Weil divisors is induced by an isomorphism of schemes;
* `KLOS.preservesPrincipal_of_homeomorph` (Theorems 8.9.13 and the uncountable case):
  under the dimension/field hypotheses, every homeomorphism preserves linear equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- **Topological reconstruction** (Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*, Theorem 1.4.3).
Let `X`, `Y` be normal projective varieties over fields `K`, `L` of characteristic `0` such that
`dim X ≥ 4`, or `dim X ≥ 3` and `K`, `L` are finitely generated over `ℚ`, or `dim X ≥ 2` and
`K`, `L` are uncountable.  Then every homeomorphism `X ≃ₜ Y` is induced by an isomorphism of
schemes `X ≅ Y`.  Assembled from `exists_iso_of_preservesPrincipal` (Thm 1.5.1) and
`preservesPrincipal_of_homeomorph` (Thm 8.9.13). -/
theorem main (X Y : Scheme.{u}) (K L : Type u)
    [Field K] [Field L] [CharZero K] [CharZero L] [IrreducibleSpace X] [IrreducibleSpace Y]
    (norm_X : IsNormalScheme X) (f : X ⟶ Spec (.of K)) (proj_f : IsProjectiveHom f)
    (norm_Y : IsNormalScheme Y) (g : Y ⟶ Spec (.of L)) (proj_g : IsProjectiveHom g)
    (h : 4 ≤ topologicalKrullDim X ∨
      (3 ≤ topologicalKrullDim X ∧ Algebra.EssFiniteType ℚ K ∧ Algebra.EssFiniteType ℚ L) ∨
      (2 ≤ topologicalKrullDim X ∧ Uncountable K ∧ Uncountable L))
    (homeo : X ≃ₜ Y) : ∃ iso : X ≅ Y, (iso.hom : X → Y) = homeo := by
  have := isIntegral_of_isNormalScheme X norm_X
  have := isIntegral_of_isNormalScheme Y norm_Y
  have := isLocallyNoetherian_of_isProjectiveHom f proj_f
  have := isLocallyNoetherian_of_isProjectiveHom g proj_g
  have hdim : 2 ≤ topologicalKrullDim X := by
    rcases h with h | h | h
    · exact le_trans (by norm_num) h
    · exact le_trans (by norm_num) h.1
    · exact h.1
  exact exists_iso_of_preservesPrincipal X Y K L norm_X f proj_f norm_Y g proj_g hdim homeo
    (preservesPrincipal_of_homeomorph X Y K L norm_X f proj_f norm_Y g proj_g h homeo)

end KLOS

end
