module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2Decomp
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ReeModel

/-!
# Node `lf-SR-ReeG2`: large-field `AutCover` for `²G₂(3^{2m+1})`

`²G₂ = (U U^n U U^n U)^g · (U U^n U U^n U)`; every `U`-block is `StdCover`ed by 12 field
automorphisms (`g2_cover_N0`); aut-form `af_reeG2_std_form`; bridge `nonempty_reeGamma_equiv`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open TauCeti NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

theorem sr_g2_stdCover_univ {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
    (hK : Nat.card K = 3 ^ (2 * a + 1)) (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (ReeTag.G2.reeGamma K a))
      (Set.range (ReeTag.G2.reeGammaFieldAut K a)) (10 * (4 + (4 + (4 + 0)))) := by
  obtain ⟨w₀, hw₀, -⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨g, hg⟩ := g2_decomp hK hw₀
  have h0 := g2_cover_N0 hK h6
  have hU : StdCover (Un hK hw₀) (Set.range (ReeTag.G2.reeGammaFieldAut K a))
      (4 + (4 + (4 + 0))) := h0.conj (nG hw₀)
  exact (sr_stdCover_w5 _ _ h0 hU g).mono_set fun x _ => hg x

theorem sr_g2_stdForm {a : ℕ} (ha : 1 ≤ a) {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1))
    (β : MulAut (ReeTag.G2.reeGamma K a)) :
    ∃ g : ReeTag.G2.reeGamma K a, ∃ γ ∈ Set.range (ReeTag.G2.reeGammaFieldAut K a),
      β = MulAut.conj g * γ := by
  obtain ⟨γ, hγ, g, hg⟩ := af_reeG2_std_form a ha K hK β
  exact ⟨g, γ, hγ, hg⟩

/-- (`lf-SR-ReeG2`) -/
theorem sr_ReeG2_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex, (∃ m, d.1 = .reeG2 m) →
    K₀ < d.fieldOrder → AutCover d.Group M := by
  refine ⟨6, 10 * (4 + (4 + (4 + 0))), fun d hd hK => ?_⟩
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, rfl⟩ := hd
  have hm : 1 ≤ m := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1
  have hcard : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
    GaloisField.card 3 (2 * m + 1) (by omega)
  haveI : CharP (GaloisField 3 (2 * m + 1)) ReeTag.G2.prime :=
    CFSG.AGLEmbedding.ReeModel.instCharPGaloisFieldG2 _
  obtain ⟨e⟩ := CFSG.AGLEmbedding.ReeModel.nonempty_reeGamma_equiv m hm hv
  have h6 : 2 * (2 + 1) < Nat.card (GaloisField 3 (2 * m + 1)) := by
    rw [hcard]
    have : ValidLieTypeIndex.fieldOrder ⟨.reeG2 m, hv⟩ = 3 ^ (2 * m + 1) := by
      rw [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_reeG2]
    omega
  exact AutCover.of_mulEquiv e
    (autCover_of_stdCover (fun β => sr_g2_stdForm hm hcard β) (sr_g2_stdCover_univ hcard h6))

end NikolovSegal.Quasisimple.LargeField.SR
