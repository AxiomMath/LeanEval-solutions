module

public import LeanEval.Ore.Sporadic.BD.B3BLink
public import LeanEval.Ore.Sporadic.B.Primes.Not47Five

/-!
# `47 ∤ |C_B(u)|` for `u` of order 3

Two classes of order-3 elements (`hlink_B`): those inverted by a 2A involution (3A, exact
`|C| = 387370509926400`, `card_centralizer_of_invA`) and the rest (3B, conjugate to a fixed `tB` with
`|C(tB)| = 65303470080` — the M-3B input `hcard`).  47 divides neither.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic

/-- `47 ∤ |C_B(u)|` for every `u` of order 3, given one order-3 element `tB` with
`|C(tB)| = |C(3B)| = 65303470080`. -/
theorem B_three_not_dvd_47 (tB : B) (htB : orderOf tB = 3)
    (hcard : Nat.card (Subgroup.centralizer ({tB} : Set B)) = 65303470080)
    (u : B) (hu : orderOf u = 3) : ¬ 47 ∣ Nat.card (Subgroup.centralizer ({u} : Set B)) := by
  by_cases hA : BD.B3B.InvA' u
  · rw [CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA u hu hA]
    norm_num
  · have hconj := BD.B3B.hlink_B tB htB hcard u hu hA
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    have h : Nat.card (Subgroup.centralizer ({u} : Set B)) =
        Nat.card (Subgroup.centralizer ({tB} : Set B)) := by
      have := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.natCard_centralizer_mulEquiv
        (MulAut.conj c) tB
      simpa [MulAut.conj_apply, hc] using this
    rw [h, hcard]
    norm_num

end CFSG.LeanEval.Ore
