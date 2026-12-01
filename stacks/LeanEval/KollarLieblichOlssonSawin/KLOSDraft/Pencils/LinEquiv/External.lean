module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# External inputs of cluster P-lin (stated here; to be provided by other clusters)

* `isTPencil_of_isAlgTPencil` (book 6.3.2): **cluster P-core** (`Pencils/Core/`).
* `algTPencil_eq_of_nonComposite` (book 6.1.10 (3)/(4) + 6.3.2): **cluster P-core**.
* `exists_nice_pencil` (E1 = Bertini 10.1.2–10.1.16 for the pencil spanned by two general members
  of `|mH|`): **cluster Bertini** (`Bertini/`) with P-core.
* `mem_closure_genPairs` (book 6.5.9*, uses Bertini E1 + 10.1.15/16): **cluster Bertini**; stated
  in `Nodes.lean` since it is a node of P-lin proper.

All are stated with the standing hypotheses `NPVar X k f`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Book 6.3.2** (P-core): an algebraic t-pencil is a t-pencil. -/
theorem isTPencil_of_isAlgTPencil [IsProper f] (hX : NPVar X k f) {𝒟 : Set (Set (CodimOne X))}
    (h : IsAlgTPencil f 𝒟) : IsTPencil 𝒟 :=
  isTPencil_algTPencil hX 𝒟 h

/-- **Book 6.1.10 / 6.3.2** (P-core): replacing `F` by its algebraic closure `F'` in `K(X)` (the
Stein factorisation `π = τ ∘ π'`) does not change the t-pencil `|D|_t`. -/
theorem algTPencil_eq_of_nonComposite [IsProper f] (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∃ F' : IntermediateField k X.functionField, Algebra.trdeg k F' = 1 ∧ IsNonComposite F' ∧
        algTPencil F = algTPencil F' := by
  intro F hF
  obtain ⟨F', -, hF', hrc, -, heq⟩ := exists_isRelClosed hX F hF
  exact ⟨F', hF', hrc, heq.symm⟩

-- `exists_nice_pencil` (E1) now lives in `NicePencil/Main.lean` (import cycle with `Bridges`).

end KLOS

end
