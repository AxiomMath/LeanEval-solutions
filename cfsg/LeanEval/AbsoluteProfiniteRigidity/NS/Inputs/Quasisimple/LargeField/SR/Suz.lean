module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzCover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzDecomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Suzuki
public import CFSG.StronglyEmbedded.Catalog.Suzuki
public import CFSG.LocalAnalysis.ShultStronglyClosedTI.SuzukiModelPointStructureTransport

/-!
# Node `lf-SR-Suz`: large-field `AutCover` for `Sz(2^{2m+1})`

`Sz = U · U^W · U · U^W · U` (`sr_decomp`), each block `StdCover`ed by 6 field automorphisms
(`sr_sz_cover`, conjugated by `W`), aut-form `af_suzuki_std_form`, bridge via `SuzukiMatrixGroup`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open TauCeti NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.Blueprint CFSG.LieType.Ree CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

theorem sr_sz_stdCover_univ {a : ℕ} {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ (2 * a + 1)) (hKc : 1 * (1 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (suzukiGroup a K)) (Set.range (szFieldAut a K)) (5 * (3 + 3)) := by
  have hU := sr_sz_cover hK hKc
  let W := suzukiWElt a K
  have h1 := StdCover.prod (𝒜 := Set.range (szFieldAut a K)) (N := 5) (L := 3 + 3)
    ![_, MulAut.conj W '' _, _, MulAut.conj W '' _, _]
    (fun j => by fin_cases j <;> simp <;> first | exact hU | exact hU.conj W)
  refine h1.mono_set ?_
  intro g _
  obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := sr_decomp hK g
  refine ⟨![suzukiSElt a K a1.1 a1.2, W * suzukiSElt a K a2.1 a2.2 * W⁻¹,
    suzukiSElt a K a3.1 a3.2, W * suzukiSElt a K a4.1 a4.2 * W⁻¹, suzukiSElt a K a5.1 a5.2],
    ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [MulAut.conj_apply]
  · simp only [prodFin, List.ofFn_succ, mul_assoc]
    simp [mul_assoc, W]

theorem sr_suz_stdForm {a : ℕ} (ha : 1 ≤ a) {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ (2 * a + 1)) (β : MulAut (suzukiGroup a K)) :
    ∃ g : suzukiGroup a K, ∃ γ ∈ Set.range (szFieldAut a K), β = MulAut.conj g * γ := by
  obtain ⟨γ, hγ, g, hg⟩ := af_suzuki_std_form a ha K hK β
  exact ⟨g, γ, hγ, hg⟩

theorem sr_suz_bridge (d : ValidLieTypeIndex) (hd : ∃ m, d.1 = .suzuki m) :
    ∃ (a : ℕ) (K : Type) (_ : Field K) (_ : Finite K), 1 ≤ a ∧ Nat.card K = 2 ^ (2 * a + 1) ∧
      Nat.card K = d.fieldOrder ∧ Nonempty (d.Group ≃* suzukiGroup a K) := by
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, rfl⟩ := hd
  have hm : 1 ≤ m := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1
  have hK : Nat.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) :=
    GaloisField.card 2 (2 * m + 1) (by omega)
  refine ⟨m, GaloisField 2 (2 * m + 1), inferInstance, inferInstance, hm, hK, ?_, ?_⟩
  · rw [hK, ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_suzuki]
  · exact ⟨((CFSG.BenderSuzuki.Catalog.groupEquivSuzukiMatrixGroup hv).trans
      (CFSG.ShultStronglyClosedTI.SuzukiModel.suzukiGroupEquivSuzukiMatrixGroup hK).symm)⟩

/-- (`lf-SR-Suz`) -/
theorem sr_Suz_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex, (∃ m, d.1 = .suzuki m) →
    K₀ < d.fieldOrder → AutCover d.Group M := by
  refine ⟨2, 5 * (3 + 3), fun d hd hK => ?_⟩
  obtain ⟨a, K, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_suz_bridge d hd
  have hKc : 1 * (1 + 1) < Nat.card K := by omega
  exact AutCover.of_mulEquiv e.symm
    (autCover_of_stdCover (fun β => sr_suz_stdForm ha hKa β) (sr_sz_stdCover_univ hKa hKc))

end NikolovSegal.Quasisimple.LargeField.SR
