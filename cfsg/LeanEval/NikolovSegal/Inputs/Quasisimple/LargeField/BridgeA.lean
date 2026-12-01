module

public import CFSG.Adapters.LinearCatalog
public import CFSG.CGT.Timmesfeld75.MultPrime

/-!
# Bridge `d.Group ≃* PSL_n(K)` for catalogue type `A`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag TauCeti

/-- (`lf-A-bridge`) For `d` of type `A` and rank `≥ 2`, `d.Group ≃* projectiveSL n K` with
`n = rank + 1 ≥ 3` and `Nat.card K = d.fieldOrder`. -/
theorem bridgeA (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower) (hd : d.1 = .A r q)
    (hr : 2 ≤ r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), 3 ≤ r + 1 ∧ Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* projectiveSL (r + 1) K) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  refine ⟨GaloisField q.p q.exponent, inferInstance, inferInstance, by omega, ?_, ⟨?_⟩⟩
  · rw [GaloisField.card _ _ q.exponent_pos.ne']
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, PrimePower.card_def]
  · exact (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL _ _)

end NikolovSegal.Quasisimple.LargeField
