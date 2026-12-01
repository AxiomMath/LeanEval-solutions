module

public import LeanEval.Ore.Sporadic.BD.B3BGeneric
public import LeanEval.Ore.Sporadic.BMBridge
public import CFSG.HardMathSupport.Dickson.Sec6.I1431SporAux.ThirteenGmat

/-!
# B-3B transport, instantiated on the corpus `B` through the bridge `πB : C_Gmat(tGmat) ↠ B`

`hodd3B_of_local`: the `hodd3B` shape for `B` from
* a lift `t0 ∈ C = C_Gmat(tGmat)` of order 3 (in M-3B: the conjugate of `tbw` commuting with `tGmat`),
* the link `hlink` (every order-3 element of `B` not satisfying `A` is conjugate to `πB t0`),
* the named local hypothesis `HL`: every admissible `g ∈ C_C(t0)` is `⁅x,y⁆` or `⁅x,y⁆ · tGmat` with `x,y ∈ C`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.Monster CFSG.Monster.B CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence
  CFSG.Monster.GMS CFSG.Blueprint CFSG.LeanEval.Ore.BM
open scoped commutatorElement

/-- the central involution `tGmat` of `C` -/
@[expose] noncomputable def uC : ↥(cent tGmat) :=
  ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

/-- The element `uC` is an involution (squares to `1`). -/
theorem uC_sq : uC ^ 2 = 1 := by
  apply Subtype.ext
  have := (CFSG.HardMathSupport.Dickson.Sec6.I1431.involution_of_isConj_tGmat (t := tGmat) (IsConj.refl tGmat)).1
  simpa [uC, pow_two] using this

/-- The element `uC` commutes with every element of the centralizer of `tGmat`. -/
theorem uC_central (k : ↥(cent tGmat)) : k * uC = uC * k := by
  apply Subtype.ext
  have := Subgroup.mem_centralizer_singleton_iff.1 k.2
  simpa [uC] using this

/-- **(T) for `B`**: lifting centralisers of elements of order 3 through `πB`. -/
theorem B3B_lift_cent {t : ↥(cent tGmat)} (ht3 : t ^ 3 = 1) {b : NativeSporadic.B}
    (hb : b ∈ Subgroup.centralizer ({πB t} : Set NativeSporadic.B)) :
    ∃ g ∈ Subgroup.centralizer ({t} : Set ↥(cent tGmat)), πB g = b :=
  exists_lift_cent πB πB_surj πB_ker uC_sq uC_central ht3 hb

/-- **`hodd3B` from the local statement.** -/
theorem hodd3B_of_local (zB : NativeSporadic.B) (A : NativeSporadic.B → Prop)
    (t0 : ↥(cent tGmat)) (ht0 : t0 ^ 3 = 1)
    (hlink : ∀ t : NativeSporadic.B, orderOf t = 3 → ¬ A t → IsConj (πB t0) t)
    (HL : ∀ g ∈ Subgroup.centralizer ({t0} : Set ↥(cent tGmat)),
      πB t0 ∈ Subgroup.zpowers (πB g) → Adm zB (πB g) →
      ∃ x y : ↥(cent tGmat), g = ⁅x, y⁆ ∨ g = ⁅x, y⁆ * uC) :
    ∀ t : NativeSporadic.B, orderOf t = 3 → ¬ A t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set NativeSporadic.B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet NativeSporadic.B := by
  refine hodd3B_of_body zB (πB t0) A hlink ?_
  intro b hb hz hadm
  exact commutator_of_local πB πB_surj πB_ker uC_sq uC_central ht0
    (fun b' => πB t0 ∈ Subgroup.zpowers b' ∧ Adm zB b')
    (fun g hg hP => HL g hg hP.1 hP.2) hb ⟨hz, hadm⟩

end CFSG.LeanEval.Ore.BD.B3B
