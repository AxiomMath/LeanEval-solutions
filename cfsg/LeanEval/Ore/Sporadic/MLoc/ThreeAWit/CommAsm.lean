module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommLift

/-!
# Assembling `comm_*` from a pair of Y442 words

The commutator `⁅x, z⁆ = x z x⁻¹ z⁻¹` of `yWordC xw` and `yWordC zw` is `yWordC (xw ++ zw ++ xw.reverse ++ zw.reverse)`
(the Y442 generators are involutions).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons evalWord_append)

theorem evalWord_yGen_reverse (w : List ℕ) :
    evalWord (yGen 4 4 2) w.reverse = (evalWord (yGen 4 4 2) w)⁻¹ := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons c w ih =>
    rw [List.reverse_cons, evalWord_append, ih]
    simp only [evalWord_cons, evalWord_nil, mul_one, mul_inv_rev, yGen_inv]

/-- the commutator of two even Y442 words is the Y442 word `x z x⁻¹ z⁻¹`. -/
theorem yWordC_comm (xw zw : List ℕ) (hx : xw.length % 2 = 0) (hx' : ∀ c ∈ xw, c < 11)
    (hz : zw.length % 2 = 0) (hz' : ∀ c ∈ zw, c < 11)
    (hg : (xw ++ zw ++ xw.reverse ++ zw.reverse).length % 2 = 0)
    (hg' : ∀ c ∈ xw ++ zw ++ xw.reverse ++ zw.reverse, c < 11) :
    yWordC xw hx hx' * yWordC zw hz hz' * (yWordC xw hx hx')⁻¹ * (yWordC zw hz hz')⁻¹ =
      yWordC (xw ++ zw ++ xw.reverse ++ zw.reverse) hg hg' := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_yWordC, evalWord_append, evalWord_yGen_reverse]

/-- A pair of even Y442 words whose commutator word satisfies the two conditions gives `comm_*`. -/
theorem comm_of_words (r : Fin 108) (m a : ℕ) (xw zw : List ℕ) (hx : xw.length % 2 = 0) (hx' : ∀ c ∈ xw, c < 11)
    (hz : zw.length % 2 = 0) (hz' : ∀ c ∈ zw, c < 11)
    (hg : (xw ++ zw ++ xw.reverse ++ zw.reverse).length % 2 = 0)
    (hg' : ∀ c ∈ xw ++ zw ++ xw.reverse ++ zw.reverse, c < 11)
    (hc : IsConj (Fi24D.rep r) (yJ (yWordC (xw ++ zw ++ xw.reverse ++ zw.reverse) hg hg')))
    (hp : yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC (xw ++ zw ++ xw.reverse ++ zw.reverse) hg hg') ^ m =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ a) :
    ∃ x z : ↥(commutator (YGroup 4 4 2)),
      IsConj (Fi24D.rep r) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
      yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ m =
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ a :=
  ⟨yWordC xw hx hx', yWordC zw hz hz', by rw [yWordC_comm xw zw hx hx' hz hz' hg hg']; exact ⟨hc, hp⟩⟩

end CFSG.LeanEval.Ore.M
