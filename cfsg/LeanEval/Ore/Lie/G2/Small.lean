module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.G2.Three.Main
public import LeanEval.Ore.Lie.ExcResidue.Q4Carrier
public import LeanEval.Ore.Lie.ExcResidue.Q4TorusG2

/-!
# G2: the small fields `q ∈ {2,3,4}`

Splits `g2_small` into one sorried statement per field.  `G2(2)` is not simple (derived subgroup
`PSU₃(3)` of index 2), so that case is a contradiction.  The four real cases need a concrete
model / class data / a non-split-torus Ellers–Gordeev argument; they are to be dispatched.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- `G2(2)` is not simple. -/
theorem g2_two_not_simple (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : q.card = 2) [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) : False := by
  have h3 : 3 ≤ q.card :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  omega

/-- Ore for `G2(3)` (order 4245696). -/
theorem g2_three_ore (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : q.card = 3) [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  exact g2_three_ore_core q hv hq

/-- Ore for `G2(4)` (order 251596800). -/
theorem g2_four_ore (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : q.card = 4) [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  exact ExcResidue.ore_lie_G2_four q hv hq (fun K _ _ _ hK => ⟨ExcResidue.q4TorusG2 K hK⟩)

/-- A prime power below 8 is one of `2,3,4,5,7`. -/
theorem primePower_card_lt_eight (q : TauCeti.PrimePower) (hq : q.card < 8) :
    q.card = 2 ∨ q.card = 3 ∨ q.card = 4 ∨ q.card = 5 ∨ q.card = 7 := by
  have h1 : q.card = q.p ^ q.exponent := PrimePower.card_def q
  have hp := q.prime_p
  have he := q.exponent_pos
  have h2 := hp.two_le
  have hpe : q.p ≤ q.p ^ q.exponent := Nat.le_self_pow he.ne' _
  have hp8 : q.p < 8 := by omega
  have hp' : q.p = 2 ∨ q.p = 3 ∨ q.p = 5 ∨ q.p = 7 := by
    interval_cases h : q.p <;> first | omega | (exfalso; revert hp; decide)
  rcases hp' with h | h | h | h <;> rw [h] at h1 <;> rw [h1] at hq ⊢
  · have : q.exponent ≤ 2 := by
      by_contra hc; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 3 ≤ q.exponent by omega); omega
    interval_cases q.exponent <;> simp_all
  · have : q.exponent ≤ 1 := by
      by_contra hc; have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 2 ≤ q.exponent by omega); omega
    interval_cases q.exponent <;> simp_all
  · have : q.exponent ≤ 1 := by
      by_contra hc; have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 2 ≤ q.exponent by omega); omega
    interval_cases q.exponent <;> simp_all
  · have : q.exponent ≤ 1 := by
      by_contra hc; have := Nat.pow_le_pow_right (show 0 < 7 by norm_num) (show 2 ≤ q.exponent by omega); omega
    interval_cases q.exponent <;> simp_all

/-- Ore for `G2(q)` when route P is unavailable (`q ∈ {3,4}`, since `G2(2)` is not simple). -/
theorem g2_small (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : ¬ ExcSmall.routePGood .G2 q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  simp only [ExcSmall.routePGood, not_or, not_le] at hq
  rcases primePower_card_lt_eight q (by omega) with h | h | h | h | h
  · exact (g2_two_not_simple q hv h hnc).elim
  · exact g2_three_ore q hv h hnc
  · exact g2_four_ore q hv h hnc
  · exact absurd h hq.1
  · omega

end CFSG.LeanEval.Ore
