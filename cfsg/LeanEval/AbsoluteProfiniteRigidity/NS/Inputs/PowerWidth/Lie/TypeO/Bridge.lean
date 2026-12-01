module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeO.Models
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierO

/-!
# Carrier bridges for the orthogonal families (node `pw-lie-o`, helper `Bridge`)

Copy of `Width/CarrierO.lean` (`commWidthLE_typeB_odd`, `commWidthLE_typeD`, `commWidthLE_typeTwistedD`)
with `PowWidthLE`; the field is `fixedField d` (of cardinality `d.fieldOrder`), the hypothesis is the
width of `SL_m(K)` for every field of that cardinality.
-/

public section

namespace NikolovSegal.PowerWidth.OmPow

open TauCeti CFSG.Open NikolovSegal.Quasisimple.Width

theorem powWidthLE_typeB_odd (q : ℕ) (d : ValidLieTypeIndex) (r : ℕ) (q' : PrimePower)
    (hd : d.1 = .B r q') (hp : q'.p ≠ 2) (hr : 3 ≤ r)
    (hSL : ∀ (K : Type) [Field K] [Finite K], Nat.card K = d.fieldOrder →
      PowWidthLE (Matrix.SpecialLinearGroup (Fin r) K) q 32) :
    PowWidthLE d.Group q 544 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.B r q', hv⟩
  have h2 : (2 : ↥(ValidLieTypeIndex.fixedField ⟨.B r q', hv⟩)) ≠ 0 := by
    refine two_ne_zero_of_card (p := ValidLieTypeIndex.characteristic ⟨.B r q', hv⟩)
      (f := ValidLieTypeIndex.fieldExponent ⟨.B r q', hv⟩) ?_ ?_ ?_
    · exact ValidLieTypeIndex.characteristic_prime _
    · intro h; exact hp ((LieTypeIndex.characteristic_B r q').symm.trans h)
    · rw [ValidLieTypeIndex.card_fixedField, ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]
  have := OmPow.om_odd_powWidth q h2 hr
    (hSL _ (ValidLieTypeIndex.card_fixedField ⟨.B r q', hv⟩))
  exact PowWidthLE.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd r q' hv hp hr).symm
    (OmPow.powWidthLE_statedProj _ this)

theorem powWidthLE_typeD (q : ℕ) (d : ValidLieTypeIndex) (r : ℕ) (q' : PrimePower)
    (hd : d.1 = .D r q')
    (hSL : ∀ (K : Type) [Field K] [Finite K], Nat.card K = d.fieldOrder →
      PowWidthLE (Matrix.SpecialLinearGroup (Fin (r - 1)) K) q 32) :
    PowWidthLE d.Group q 544 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.D r q', hv⟩
  have := OmPow.om_plus_powWidth (K := ↥(ValidLieTypeIndex.fixedField ⟨.D r q', hv⟩)) q hr
    (hSL _ (ValidLieTypeIndex.card_fixedField ⟨.D r q', hv⟩))
  exact PowWidthLE.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid r q' hv).symm
    (OmPow.powWidthLE_statedProj _ this)

theorem powWidthLE_typeTwistedD (q : ℕ) (d : ValidLieTypeIndex) (r : ℕ) (q' : PrimePower)
    (hd : d.1 = .twistedD r q')
    (hSL : ∀ (K : Type) [Field K] [Finite K], Nat.card K = d.fieldOrder →
      PowWidthLE (Matrix.SpecialLinearGroup (Fin (r - 1)) K) q 32) :
    PowWidthLE d.Group q 544 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.twistedD r q', hv⟩
  obtain ⟨b, c, hirr, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid r q' hv
  have := OmPow.om_minus_powWidth q hr hirr
    (hSL _ (ValidLieTypeIndex.card_fixedField ⟨.twistedD r q', hv⟩))
  exact PowWidthLE.of_mulEquiv e.symm (OmPow.powWidthLE_statedProj _ this)

end NikolovSegal.PowerWidth.OmPow
