module

public import LeanEval.Ore.Sporadic.J4D.Defs
public import LeanEval.Ore.Sporadic.Local.CyclicJ4Model
public import LeanEval.Ore.Sporadic.J4Two.Main
public import LeanEval.Ore.Sporadic.J4.P.P7U
public import LeanEval.Ore.Sporadic.J4.P.P11
public import LeanEval.Ore.Sporadic.J4.P5.P5
public import LeanEval.Ore.Sporadic.J4D.Odd3
public import LeanEval.Ore.Sporadic.J4D.Odd11
public import LeanEval.Ore.Sporadic.J4C.Cover
public import LeanEval.Ore.Sporadic.J4C.Top
public import LeanEval.Ore.Sporadic.J4D.C11A.Bound
public import LeanEval.Ore.Sporadic.J4.P11A.Main11

/-!
# J4: the sorried inputs of the priority covering (`L0′`)

Group `J = CFSG.Sporadic.J4.J` (112×112 over F₂), `H₂ = Hj = 2^11:M24`.

* 2-elements: `h2_elements` (unowned).
* `p ∈ {29, 31, 37, 43}`: `C(z) = ⟨z⟩` from `j4_big_centralizers` (s-cyclic) given `J4_hsmall` (small-prime
  centralisers are prime to `29·31·37·43`) and one normaliser witness per prime.
* `p = 23`: **no input** (`J4_P23`, `J4_card_centralizer_x23`, s-J4-P / s-J4-local).
* `p ∈ {3, 5, 7, 11}`: root sets `T p`, classification `hT_p`, covering `hodd_p` (named sorries).
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4 CFSG.LeanEval.Ore.Cyclic

/-! ### 2-elements (proved: J4-2) -/

/-- every 2-element of `Hj = 2^11:M24` is a commutator in `J4` -/
theorem h2_elements : ∀ g ∈ H2, (∃ k, orderOf g = 2 ^ k) → g ∈ commutatorSet J :=
  CFSG.LeanEval.Ore.J4Two.h2_elements_J4

/-! ### big primes 29, 31, 37, 43: `C(z) = ⟨z⟩` and the normaliser witnesses are in `Cyclic.J4Model` (s-cyclic) -/

/-! ### the small primes 3, 5, 7, 11 -/

/-- the covering for 3A: `g ∈ C(3A)` with `3A ∈ ⟨g⟩` is a commutator (**named input**: 59f92122, `C(3A) = 6.M22`).
`T3`, `hT_3` are in `J4D/Odd3.lean`. -/
theorem hodd_3 : HOddSet 3 T3 := hodd_3_of_cover rfl CFSG.LeanEval.Ore.J4C.c_cE_cover

/-- order 5: `fiveElt` (`J4_P5`, s-J4-P); no input -/
theorem hodd_5_t5 : HOddT 5 CFSG.Sporadic.J4.QT2.fiveElt := CFSG.LeanEval.Ore.J4P5.J4_P5

/-- order 7: `x7` (`J4_P7_unc`, s-J4-P); no input -/
theorem hodd_7_x7 : HOddT 7 CFSG.LeanEval.Ore.J4Loc.x7 := CFSG.LeanEval.Ore.J4P.J4_P7_unc

/-- an element of the class 11A (the other order-11 class besides the class of `pJ`, 11B) -/
noncomputable def r11A : J := CFSG.Sporadic.J4Schreier.qz

/-- root set for 11: `pJ` (11B) and an 11A representative -/
@[expose] noncomputable def T11 : Set J := {CFSG.EvenSporadicStandard.J4Std.Data11.pJ, r11A}

theorem hT_11 : ∀ s : J, orderOf s = 11 → ∃ t ∈ T11, IsConj t s := by
  intro s hs
  rcases eleven_classes s hs with h | h
  · exact ⟨r11A, Or.inr rfl, h⟩
  · exact ⟨CFSG.EvenSporadicStandard.J4Std.Data11.pJ, Or.inl rfl, (pJ_conj_qx.symm).trans h⟩

/-- covering for 11B: `J4_P11B` (s-J4-P) -/
theorem hodd_11B : HOddT 11 CFSG.EvenSporadicStandard.J4Std.Data11.pJ :=
  CFSG.LeanEval.Ore.J4P.J4_P11B

/-- **Covering for 11A**: `g ∈ C(qz)` with `qz ∈ ⟨g⟩` and no factor 3, 5, 7 in `|g|` is a commutator.
From `|C(qz)| ≤ 31944` (`C11A.card_centralizer_qz_le`, fa095fff) and the kernel-checked quaternion/witness data in
`J4/P11A` (`hodd_11A_of_bound`). -/
theorem hodd_11A : HOddT 11 r11A :=
  CFSG.LeanEval.Ore.J4P11A.hodd_11A_of_bound CFSG.LeanEval.Ore.J4D.C11A.card_centralizer_qz_le

theorem hodd_11 : HOddSet 11 T11 := by
  intro t ht _
  rcases ht with rfl | rfl
  · exact hodd_11B
  · exact hodd_11A

end CFSG.LeanEval.Ore.J4D
