module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel

/-!
# Node `lf-E-bridge`: transfer to the catalogue carriers `d.Group`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley TauCeti

/-- (`lf-E-bridge`) For `d` of type `E6`, `E7`, `E8` (parameter `q`), `d.Group ≃* adjointGroup τ K`
with `Nat.card K = d.fieldOrder`.  Corpus: `CFSG.TauCetiBridge.Even.chevalleyBridgesAll`,
`CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup` (`Cat d = (CFSGIndex.lie d).Group`). -/
theorem bridgeE (d : ValidLieTypeIndex) (hd : (∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q) ∨
    (∃ q, d.1 = .E8 q)) :
    ∃ (τ : Tag) (K : Type) (_ : Field K) (_ : Finite K), IsE τ ∧ Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* adjointGroup τ K) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  have hB := CFSG.TauCetiBridge.Even.chevalleyBridgesAll
  rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.e6 q hv
    exact ⟨.E6, K, inferInstance, inferInstance, Or.inl rfl,
      hK.trans (LieTypeIndex.fieldOrder_E6 q).symm, ⟨e⟩⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.e7 q hv
    exact ⟨.E7, K, inferInstance, inferInstance, Or.inr (Or.inl rfl),
      hK.trans (LieTypeIndex.fieldOrder_E7 q).symm, ⟨e⟩⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.e8 q hv
    exact ⟨.E8, K, inferInstance, inferInstance, Or.inr (Or.inr rfl),
      hK.trans (LieTypeIndex.fieldOrder_E8 q).symm, ⟨e⟩⟩

/-- (`lf-E`) `AutCover` for the catalogue carriers of type `E6, E7, E8` over large fields. -/
theorem lie_autCover_E : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    ((∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q) ∨ (∃ q, d.1 = .E8 q)) →
      K₀ < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨K₀, M, h⟩ := ex_autCover_adjoint
  refine ⟨K₀, M, fun d hd hK => ?_⟩
  obtain ⟨τ, K, _, _, hτ, hcard, ⟨e⟩⟩ := bridgeE d hd
  exact AutCover.of_mulEquiv e.symm (h τ hτ K (hcard ▸ hK))

end NikolovSegal.Quasisimple.LargeField.E
