module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Models
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierU

/-!
# Carrier bridge for type `²A` (node `pw-lie-u`, helper `Bridge`): copy of `Width/CarrierU.lean`.
-/

public section

namespace NikolovSegal.PowerWidth.UPow

open TauCeti

theorem powWidthLE_typeTwistedA (q : ℕ) (d : ValidLieTypeIndex) (r : ℕ) (q' : PrimePower)
    (hd : d.1 = .twistedA r q') (hr : 6 ≤ r + 1)
    (hSL : ∀ (K : Type) [Field K] [Finite K], Nat.card K = q'.card ^ 2 →
      PowWidthLE (Matrix.SpecialLinearGroup (Fin ((r + 1) / 2)) K) q 32) :
    PowWidthLE d.Group q 1760 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hp : Fact (ValidLieTypeIndex.characteristic ⟨.twistedA r q', hv⟩).Prime := ⟨by
    have := ValidLieTypeIndex.characteristic_prime ⟨.twistedA r q', hv⟩
    exact this⟩
  have hK : Nat.card (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA r q', hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA r q', hv⟩)) =
      (ValidLieTypeIndex.characteristic ⟨.twistedA r q', hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA r q', hv⟩) ^ 2 := by
    rw [GaloisField.card _ _ (by have := ValidLieTypeIndex.fieldExponent_pos ⟨.twistedA r q', hv⟩; omega),
      pow_mul']
  have hq'c : q'.card = ValidLieTypeIndex.characteristic ⟨.twistedA r q', hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA r q', hv⟩ := by
    rw [← ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]
    simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_twistedA]
  exact PowWidthLE.of_mulEquiv
    (CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj r q' hv).symm
    (statedProj_statedSU_pow hK hr q (hSL _ (by rw [hK, hq'c])))

end NikolovSegal.PowerWidth.UPow
