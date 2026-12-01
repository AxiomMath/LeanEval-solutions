module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.TwistedE6.Two
public import LeanEval.Ore.Lie.TwistedE6.Three
public import LeanEval.Ore.Lie.TwistedE6.Four

/-!
# ²E6(q), `q ∈ {2,3,4}`: sorried statement (owner: exceptional small-q residue strategist)

`q ≤ 6`, `q ≠ 5` (so `q ≤ 4`, since 6 is not a prime power). Neither the Gauss step (long–long edge
needs `4 < q`) nor route P (needs `ord λ > m` with `λ ∈ F_q^×`) applies; see tasks/2e6.md.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

theorem tiny_cases (p e : ℕ) (hp : p.Prime) (he : 0 < e) (hq : p ^ e ≤ 6) (h5 : p ^ e ≠ 5) :
    p ^ e = 2 ∨ p ^ e = 3 ∨ p ^ e = 4 := by
  have hp2 := hp.two_le
  have hp6 : p ≤ 6 := le_trans (Nat.le_self_pow he.ne' p) hq
  have he3 : e < 3 := by
    by_contra h
    push Not at h
    have h1 : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
    omega
  interval_cases p <;> interval_cases e <;> first
    | (norm_num; done)
    | (exfalso; exact absurd hp (by decide))
    | (exfalso; norm_num at hq; done)
    | (exfalso; norm_num at h5; done)

theorem twistedE6_tiny (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent ≤ 6) (h5 : q.p ^ q.exponent ≠ 5)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  have hcases := tiny_cases q.p q.exponent q.prime_p q.exponent_pos hq h5
  rcases hcases with h | h | h
  · exact twistedE6_two q hv h hnc
  · exact twistedE6_three q hv h hnc
  · exact twistedE6_four q hv h hnc

end CFSG.LeanEval.Ore
