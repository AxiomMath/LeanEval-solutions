module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Ample.Hyperplane

set_option maxSynthPendingDepth 3

/-!
# External facts used by the degree cluster (all now proved elsewhere)

* `exists_isAmpleDiv_deg` — an ample `ℚ`-Cartier Weil divisor exists on a projective normal variety:
  **Picard cluster**.
* `isTPencil_algTPencil` — book 6.3.2, `algTPencil F` is a t-pencil (base locus `pencilBase F`):
  **P-core** (statement here is a placeholder; B-lead to reconcile names).
* `exists_nonComposite` — an algebraic t-pencil is `algTPencil F` for `F` algebraically closed in
  `K(X)` (replace `F` by its algebraic closure in `K(X)`; book 6.3.2 "composite" remark):
  **P-core**.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- An ample `ℚ`-Cartier Weil divisor exists. -/
theorem exists_isAmpleDiv_deg {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) [IsIntegral X]
    [IsLocallyNoetherian X] : ∃ H : Div X, H.IsFin ∧ IsAmpleDiv H :=
  Pdeg.exists_isAmpleDiv_fin hX

/-- **Book 6.3.2** (P-core). -/
theorem isTPencil_algTPencil [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
    [IsProper f] (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X))) (h : IsAlgTPencil f 𝒟) :
    IsTPencil 𝒟 := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨_, isTPencilWith_pTPencil hX F hF⟩

end KLOS

end
