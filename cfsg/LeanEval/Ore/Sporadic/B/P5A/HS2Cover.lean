module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveHS

/-!
# P5A: the named hypothesis `HS2Cover` (outer coset of `C(sFiveA)`)

`C(t) = ⟨t⟩ × HS:2` for `t = sFiveA`; `K = ⟨t⟩ ⊔ E` is the index-2 part with `E ≃* HS`.
`HS2Cover reps` says every `g ∈ C(t) \ K` with `t ∈ ⟨g⟩` and `3 ∤ o(g)` is `C(t)`-conjugate to
`t^a * (reps i)^n`. The eight reps are the outer classes 2c 2d 4d 4e 4f 8c 8d 14a of `HS:2`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271

/-- `⟨t⟩ ⊔ E`, the index-2 subgroup of `C(sFiveA)`. -/
@[expose] noncomputable def KFiveA : Subgroup B :=
  Subgroup.zpowers sFiveA ⊔ Subgroup.closure ({hsAFive, hsBFive} : Set B)

/-- The outer-coset cover of `C(sFiveA)` by eight representatives. -/
structure HS2Cover (reps : Fin 8 → B) : Prop where
  mem : ∀ i, reps i ∈ Subgroup.centralizer ({sFiveA} : Set B) ∧ reps i ∉ KFiveA
  ord : ∀ i, orderOf (reps i) = ![2, 2, 4, 4, 4, 8, 8, 14] i
  cover : ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set B), g ∉ KFiveA →
    sFiveA ∈ Subgroup.zpowers g → ¬ 3 ∣ orderOf g →
    ∃ (i : Fin 8) (c : B) (a n : ℕ), c ∈ Subgroup.centralizer ({sFiveA} : Set B) ∧
      c * g * c⁻¹ = sFiveA ^ a * reps i ^ n

end CFSG.LeanEval.Ore.P5A
