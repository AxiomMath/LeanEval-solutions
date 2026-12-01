module

public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst

/-!
# `L3Bres9`, non-free case, sub-leaf 1: the involution of `⟨g₂⟩`

If `g₂ ≠ 1` is a `2`-element commuting with `g₃` and the involution `y = g₂^{2^{b-1}} ∈ ⟨g₂⟩` has
`mfix (ρ y) ≠ 8` (equivalently `rk (ρ y - 1) ≠ 4`; GAP: for every `2`-element `D` of `C(A)`,
`A` non-free, the involution `D^{ord/2}` is either `-1`, or of rank `8`, or of rank `4`), then `y` itself
is a `2B` involution commuting with `g₃ g₂`.  No cover datum is needed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- The direct situation: `g₂ ≠ 1` and its involution `g₂^{2^{b-1}}` has `mfix ≠ 8`. -/
def TwoPartDirect (G2 : H0) : Prop :=
  G2 ≠ 1 ∧ ∃ b : ℕ, orderOf G2 = 2 ^ b ∧ mfix (rhoH0 (G2 ^ 2 ^ (b - 1))) ≠ 8

/-- The involution `g₂^{2^{b-1}}` of a nontrivial commuting `2`-part is `2B` as soon as its
`ρ`-image has `mfix ≠ 8`. -/
theorem exists_2B_two_part (I : MainIn bridge_holds) (G3 G2 : H0) (hc : G3 * G2 = G2 * G3)
    (b : ℕ) (hb : orderOf G2 = 2 ^ b) (hne : G2 ≠ 1)
    (hmf : mfix (rhoH0 (G2 ^ 2 ^ (b - 1))) ≠ 8) :
    ∃ x : Gmat, IsConj xGmat x ∧ x * ((G3 * G2 : H0) : Gmat) = ((G3 * G2 : H0) : Gmat) * x := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hne (orderOf_eq_one_iff.mp (by simpa using hb))
  have hdvd : 2 ^ (b - 1) ∣ orderOf G2 := by
    rw [hb]; exact pow_dvd_pow 2 (Nat.sub_le b 1)
  have ho : orderOf (G2 ^ 2 ^ (b - 1)) = 2 := by
    rw [orderOf_pow_of_dvd (by positivity) hdvd, hb]
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb0), pow_succ]
    simp
  refine ⟨((G2 ^ 2 ^ (b - 1) : H0) : Gmat), h2B_of I _ ho hmf, ?_⟩
  have h1 : Commute (G2 ^ 2 ^ (b - 1)) G3 := Commute.pow_left (show Commute G2 G3 from hc.symm) _
  have h2 : Commute (G2 ^ 2 ^ (b - 1)) G2 := Commute.pow_left (Commute.refl G2) _
  have := (h1.mul_right h2).eq
  exact congrArg Subtype.val (by simpa [mul_assoc] using this)

/-- From the direct 2-part datum for `G2` (commuting with `G3`), produce a 2B involution (conjugate
to `xGmat`) commuting with `G3 * G2`. -/
theorem exists_2B_of_direct (I : MainIn bridge_holds) (G3 G2 : H0) (hc : G3 * G2 = G2 * G3)
    (h : TwoPartDirect G2) :
    ∃ x : Gmat, IsConj xGmat x ∧ x * ((G3 * G2 : H0) : Gmat) = ((G3 * G2 : H0) : Gmat) * x := by
  obtain ⟨hne, b, hb, hm⟩ := h
  exact exists_2B_two_part I G3 G2 hc b hb hne hm

end CFSG.LeanEval.Ore.M
