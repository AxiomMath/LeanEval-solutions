module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Generic
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Stated
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti

/-!
# Width of the type-`²A` catalogue carriers (node `qs-wtrU`)

`d.Group ≃* PSU_{r+1}(q)` and the uniform bound `43` of `Width.SU` for `r + 1 ≥ 6`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open TauCeti CFSG.Open

theorem commWidthLE_typeTwistedA (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .twistedA r q) (hr : 6 ≤ r + 1) : CommWidthLE d.Group 43 := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hp : Fact (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩).Prime := ⟨by
    have := ValidLieTypeIndex.characteristic_prime ⟨.twistedA r q, hv⟩
    exact this⟩
  have hK : Nat.card (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩)) =
      (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩) ^ 2 := by
    rw [GaloisField.card _ _ (by have := ValidLieTypeIndex.fieldExponent_pos ⟨.twistedA r q,
                                   hv⟩; omega),
      pow_mul']
  exact CommWidthLE.of_mulEquiv (CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj r q
    hv).symm
    (SU.commWidthLE_statedProj hK hr)

end NikolovSegal.Quasisimple.Width
