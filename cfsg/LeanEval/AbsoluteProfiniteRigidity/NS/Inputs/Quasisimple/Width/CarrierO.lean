module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Stated
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd

/-!
# Width of the orthogonal catalogue carriers (node `qs-wtrO`)

Types `B_r` (odd characteristic, `r ≥ 3`), `D_r`, `²D_r` (`r ≥ 4`): `d.Group ≃* PΩ(…)`, and the
bounds `omC |K|` of `Width.Om.Stated` with `|K| = d.fieldOrder`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open TauCeti CFSG.Open

theorem two_ne_zero_of_card {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hK : Nat.card K = p ^ f) : (2 : K) ≠ 0 := by
  intro h
  haveI := Fintype.ofFinite K
  have h2 : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h)
  have hprime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hc : ringChar K = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 h2
  haveI : CharP K 2 := hc ▸ ringChar.charP K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [← Nat.card_eq_fintype_card, hK] at hn
  have hf : f ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := K)
    rw [pow_zero] at hK
    omega
  have : p ∣ 2 ^ (n : ℕ) := by rw [← hn]; exact dvd_pow_self p hf
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))

theorem commWidthLE_typeB_odd (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .B r q) (hp : q.p ≠ 2) (hr : 3 ≤ r) :
    CommWidthLE d.Group (Om.omC d.fieldOrder) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.B r q, hv⟩
  have h2 : (2 : ↥(ValidLieTypeIndex.fixedField ⟨.B r q, hv⟩)) ≠ 0 := by
    refine two_ne_zero_of_card (p := ValidLieTypeIndex.characteristic ⟨.B r q, hv⟩)
      (f := ValidLieTypeIndex.fieldExponent ⟨.B r q, hv⟩) ?_ ?_ ?_
    · exact ValidLieTypeIndex.characteristic_prime _
    · intro h; exact hp ((LieTypeIndex.characteristic_B r q).symm.trans h)
    · rw [ValidLieTypeIndex.card_fixedField, ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]
  have := Om.pom_odd_commWidth h2 hr
  rw [ValidLieTypeIndex.card_fixedField] at this
  exact CommWidthLE.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd r q hv hp hr).symm this

theorem commWidthLE_typeD (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .D r q) : CommWidthLE d.Group (Om.omC d.fieldOrder) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.D r q, hv⟩
  have := Om.pom_plus_commWidth (K := ↥(ValidLieTypeIndex.fixedField ⟨.D r q, hv⟩)) hr
  rw [ValidLieTypeIndex.card_fixedField] at this
  exact CommWidthLE.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid r q hv).symm this

theorem commWidthLE_typeTwistedD (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .twistedD r q) : CommWidthLE d.Group (Om.omC d.fieldOrder) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  haveI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.twistedD r q, hv⟩
  obtain ⟨b, c, hirr, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid r q hv
  have := Om.pom_minus_commWidth hr hirr
  rw [ValidLieTypeIndex.card_fixedField] at this
  exact CommWidthLE.of_mulEquiv e.symm this

end NikolovSegal.Quasisimple.Width
