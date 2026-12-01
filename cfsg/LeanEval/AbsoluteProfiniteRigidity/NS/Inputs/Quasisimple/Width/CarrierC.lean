module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Rank2
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeCCarrier
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge

/-!
# Width of the symplectic catalogue carriers (node `qs-wtrBC`)

* type `C_r` (`r ≥ 3`): `d.Group ≃* PSp_{2r}(K)`, width `≤ 25`;
* type `B_2`: `d.Group ≃* PSp_4(K)`, `|K| ≥ 4`, width `≤ 12`;
* type `B_r`, `r ≥ 3`, characteristic `2`: `d.Group ≃* PSp_{2r}(K)`, width `≤ 25`.

All bounds are uniform in the field.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open TauCeti CFSG.Open

theorem commWidthLE_typeC (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .C r q) : CommWidthLE d.Group 25 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr : 3 ≤ r :=
    ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.C r q, hv⟩
  exact CommWidthLE.of_mulEquiv (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj r q hv).symm
    (Sp.psp_commWidth hr)

theorem commWidthLE_typeB_two (d : ValidLieTypeIndex) (q : PrimePower)
    (hd : d.1 = .B 2 q) : CommWidthLE d.Group 12 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.B 2 q, hv⟩
  have h4 : 4 ≤ Nat.card ↥(ValidLieTypeIndex.fixedField ⟨.B 2 q, hv⟩) := by
    rw [ValidLieTypeIndex.card_fixedField]
    exact (TauCeti.TypeB2LieIndex.of q hv).four_le_fieldOrder
  exact CommWidthLE.of_mulEquiv (CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv).symm
    (Sp.psp4_commWidth (by omega))

theorem commWidthLE_typeB_char_two (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .B r q) (hp : q.p = 2) (hr : 3 ≤ r) : CommWidthLE d.Group 25 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.B r q, hv⟩
  exact CommWidthLE.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj r q hv hp hr).symm
    (Sp.psp_commWidth hr)

/-- Types `C` and `B` (the latter in characteristic `2`, or of rank `2`): uniform width `≤ 25`. -/
theorem commWidthLE_typeBC (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .C r q ∨ (d.1 = .B r q ∧ (q.p = 2 ∨ r = 2))) : CommWidthLE d.Group 25 := by
  rcases hd with hd | ⟨hd, hp | hr⟩
  · exact commWidthLE_typeC d r q hd
  · have hr3 : 3 ≤ r ∨ r = 2 := by
      have := ((LieTypeIndex.inStandardRange_iff _).1
        ((LieTypeIndex.valid_iff _).1 d.2).1)
      rw [hd] at this
      omega
    rcases hr3 with h | rfl
    · exact commWidthLE_typeB_char_two d r q hd hp h
    · exact CommWidthLE.mono (by norm_num) (commWidthLE_typeB_two d q hd)
  · subst hr
    exact CommWidthLE.mono (by norm_num) (commWidthLE_typeB_two d q hd)

end NikolovSegal.Quasisimple.Width
