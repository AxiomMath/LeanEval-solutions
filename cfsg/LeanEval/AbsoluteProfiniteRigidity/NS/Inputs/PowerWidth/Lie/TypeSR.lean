module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeSR.Suzuki
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeSR.ReeG2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeSR.ReeF4
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Suz
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Bridge
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ReeModel

/-! # Suzuki, Ree (²B2, ²G2, ²F4) and Tits (node `pw-lie-sr`; see `tasks/pw-lie-sr.md`) -/

public noncomputable section

namespace NikolovSegal.PowerWidth

open TauCeti CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField.SR

theorem typeSR_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ m, i = .suzuki m) ∨ (∃ m, i = .reeG2 m) ∨ (∃ m, i = .reeF4 m) ∨ i = .tits) := by
  obtain ⟨Ns, Ks, hs⟩ := suzuki_powWidth q hq
  obtain ⟨N2, K2, h2⟩ := reeG2_powWidth q hq
  obtain ⟨N4, K4, h4⟩ := reeF4_powWidth q hq
  set K₀ := max Ks (max K2 K4) with hK₀
  refine ⟨max Ns (max N2 N4),
    ((fun m => LieTypeIndex.suzuki m) '' Set.Iic K₀) ∪
      (((fun m => LieTypeIndex.reeG2 m) '' Set.Iic K₀) ∪
        (((fun m => LieTypeIndex.reeF4 m) '' Set.Iic K₀) ∪ {LieTypeIndex.tits})),
    ((Set.finite_Iic K₀).image _).union (((Set.finite_Iic K₀).image _).union
      (((Set.finite_Iic K₀).image _).union (Set.finite_singleton _))), ?_⟩
  rintro d hd hdE
  rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | hm
  · obtain ⟨a, K, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_suz_bridge d ⟨m, hm⟩
    have hK : K₀ < Nat.card K := by
      by_contra hle
      push Not at hle
      apply hdE
      have hfo : d.fieldOrder = 2 ^ (2 * m + 1) := by
        simp only [ValidLieTypeIndex.fieldOrder, hm, LieTypeIndex.fieldOrder_suzuki]
      have : m < 2 ^ (2 * m + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Or.inl ⟨m, (by show m ≤ K₀; omega), hm.symm⟩
    refine PowWidthLE.of_mulEquiv e.symm ?_
    exact (hs a K hKa (lt_of_le_of_lt (le_max_left _ _) hK)).mono (le_max_left _ _)
  · obtain ⟨d0, hv⟩ := d
    simp only at hm
    subst hm
    have hm1 : 1 ≤ m := by
      rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
      exact hv.1
    have hcard : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
      GaloisField.card 3 (2 * m + 1) (by omega)
    haveI : CharP (GaloisField 3 (2 * m + 1)) ReeTag.G2.prime :=
      CFSG.AGLEmbedding.ReeModel.instCharPGaloisFieldG2 _
    obtain ⟨e⟩ := CFSG.AGLEmbedding.ReeModel.nonempty_reeGamma_equiv m hm1 hv
    have hK : K₀ < Nat.card (GaloisField 3 (2 * m + 1)) := by
      by_contra hle
      push Not at hle
      apply hdE
      have : m < 3 ^ (2 * m + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Or.inr (Or.inl ⟨m, (by show m ≤ K₀; omega), rfl⟩)
    refine PowWidthLE.of_mulEquiv e ?_
    exact (h2 m _ hcard (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK)).mono
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · obtain ⟨a, K, _, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_f4_bridge d ⟨m, hm⟩
    have hK : K₀ < Nat.card K := by
      by_contra hle
      push Not at hle
      apply hdE
      have hfo : d.fieldOrder = 2 ^ (2 * m + 1) := by
        simp only [ValidLieTypeIndex.fieldOrder, hm, LieTypeIndex.fieldOrder_reeF4]
      have : m < 2 ^ (2 * m + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Or.inr (Or.inr (Or.inl ⟨m, (by show m ≤ K₀; omega), hm.symm⟩))
    refine PowWidthLE.of_mulEquiv e ?_
    exact (h4 a K ha hKa (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK)).mono
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact absurd (Or.inr (Or.inr (Or.inr (by rw [hm]; rfl)))) hdE

end NikolovSegal.PowerWidth
