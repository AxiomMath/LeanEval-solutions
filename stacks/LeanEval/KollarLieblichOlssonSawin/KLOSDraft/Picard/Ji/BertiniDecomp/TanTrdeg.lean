module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.ImageDim

set_option maxSynthPendingDepth 3


/-!
# Transcendence degree of the function field (WP4)

-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini KLOS.Bertini.Jouanolou
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.Tan

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- **WP4.**  For `X` integral of finite type over a field `k` with `dim X = n`, the function field
has transcendence degree `n` over `k` (`topologicalKrullDim_closure_singleton_eq_trdeg`,
`topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` of Stacks). -/
theorem trdeg_functionField [IsIntegral X] [LocallyOfFiniteType f] {n : ℕ}
    (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    letI := KLOS.functionFieldAlgebra f
    Algebra.trdeg k X.functionField = (n : Cardinal) := by
  letI := KLOS.functionFieldAlgebra f
  have h := KLOS.Serre.topologicalKrullDim_eq_trdeg_functionField (k := k) f
  rw [hdim] at h
  have h2 : (n : ℕ∞) = Cardinal.toENat (Algebra.trdeg k X.functionField) := by
    exact_mod_cast h
  have hlt : Algebra.trdeg k X.functionField < Cardinal.aleph0 := by
    by_contra hge
    rw [not_lt] at hge
    rw [Cardinal.toENat_eq_top.2 hge] at h2
    exact ENat.coe_ne_top n h2
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
  rw [hm] at h2 ⊢
  simp at h2
  rw [h2]

end KLOS.Ji.Tan

end
