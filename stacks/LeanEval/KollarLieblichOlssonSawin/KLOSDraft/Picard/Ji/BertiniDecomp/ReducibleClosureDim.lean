module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniConverse

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The reducible members of `V ⊇ Veronese` form a closed cone of codimension `≥ 2`

For `k` algebraically closed and `(X, L₀, n, d, V)` as in Ji Lemma 2.13 (`Setup213`), the set
`R = {w ∈ V | Z(w) reducible}` is a constructible cone (`isZConstr_irreducible`,
`locus_smul_of_ne_zero`) avoided by a general line of `V` (`avoided_reducible`), hence its Zariski
closure has dimension `≤ dim V - 2` (`closureDim_add_two_le_of_avoided`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L₀ : X.Modules}
  [IsInvertibleModule X L₀] {n d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}

/-- **Codimension `≥ 2` of the reducible locus** (Ji Lemma 2.13 / Cor 2.15, dimension form): for `k`
algebraically closed the Zariski closure of `{w ∈ V | Z(w) not irreducible}` has dimension
`≤ dim V - 2`. -/
theorem closureDim_reducible_add_two_le [IsAlgClosed k] (h : Setup213 f L₀ n d V)
    [FiniteDimensional k V] :
    closureDim (k := k) {w : V | ¬ IsIrreducible (locus w)} + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) := by
  refine closureDim_add_two_le_of_avoided _ (isZConstr_irreducible h).compl ?_
    (avoided_reducible h)
  intro t ht c hc
  simpa [locus_smul_of_ne_zero hc] using ht

end KLOS.Ji

end
