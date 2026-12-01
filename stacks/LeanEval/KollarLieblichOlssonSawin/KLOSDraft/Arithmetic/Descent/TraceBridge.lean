module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceInvariance
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes

set_option maxSynthPendingDepth 3

/-!
# D5: bridge from the Chow trace over `k̄` to the `TraceData` of NTD

`lnt_for_ntd` (in `Nodes.lean`) asks for a finite extension `k₁/k`, an abelian variety `B/k₁` and
`τ : B_A ⟶ J` in functor-of-points form with generically finite kernel and the decomposition
`s = τ(x) · g` for every section over an algebraically closed `Ω ⊇ k₁`.  It is derived from
* the maximal constant pair `(B, τ)` over `k̄` (`Trace.lean`, `exists_chow_trace`),
* the invariance `J(U_Ω) = τB(Ω) + J(U_k̄)` (`TraceInvariance.lean`, `sections_eq_trace_add`),
* the Lang–Néron finiteness: `J(U_k̄) = τB(k̄) · ⟨G⟩` for a finite set `G` (hypothesis `hfg`),
and the spreading out (`TraceNodes.lean`, N1) which descends `(B, τ, G)` to a finite `k₁ ⊆ k̄`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The base `Ū = Spec Ā` over `k̄`. -/
abbrev Ubar (f : k[X]) (kbar : Type u) [Field kbar] [Algebra k kbar] :
    Over (Spec (CommRingCat.of kbar)) :=
  Over.mk (specStruct kbar (kbar ⊗[k] Localization.Away f))

/-- The base change `J̄` of `J/k[X]_f` to `Ā = k̄ ⊗_k k[X]_f`. -/
abbrev Jbar {f : k[X]} (kbar : Type u) [Field kbar] [Algebra k kbar]
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) :
    Over (Spec (CommRingCat.of (kbar ⊗[k] Localization.Away f))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k]
      kbar ⊗[k] Localization.Away f).toRingHom))).obj J

instance Jbar.grp {f : k[X]} (kbar : Type u) [Field kbar] [Algebra k kbar]
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] : GrpObj (Jbar kbar J) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k]
      kbar ⊗[k] Localization.Away f).toRingHom))).mapGrp.obj (.mk J)).grp

-- `descend_constantPair` and `traceData_of_maxConstantPair` live in `TraceBridgeMain.lean` (they need
-- `TraceRebase`, which imports this file).

end KLOS.Descent

end
