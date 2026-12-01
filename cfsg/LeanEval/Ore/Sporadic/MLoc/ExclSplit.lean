module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Excl3BInv
public import LeanEval.Ore.Sporadic.MLoc.FiveBPrime.Eleven
public import LeanEval.Ore.Sporadic.Local.SevenSMonster
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus
public import CFSG.YGroups.Y443.Tri.Finiteness
public import LeanEval.Ore.Sporadic.Local.SevenSAssemblyP
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK

/-!
# `H_Excl′` split into prime-by-prime pieces

`Cand g`: `g` has odd-order centraliser, no 7B power, no good root, and order not in
`{27, 29, 41, 59, 71}`.  `H_Excl′` says no `Cand` exists.  Pieces (all `Cand g → …`):

| piece | content | status / owner |
|---|---|---|
| `X2` | `2 ∤ o` | proved here |
| `X7` | `7 ∤ o` (7A good, 7B excluded) | proved here (`monsterSevenClasses`) |
| `X11` | `11 ∤ o` | proved (`goodRoot_of_eleven_dvd`, bcf3af8c) |
| `X3root`, `X9`, `X81` | 3-primary part: order-3 classes, `o ≠ 9`, `81 ∤ o` | M-3B (dbec1ebe / 21e0a737) |
| `X5` | `5 ∤ o` (5B root; `5` + `3B` shapes) | M-5B (a6893378 / dc11a2f2) |
| `X13` | `13 ∤ o` (13A, 13B roots) | M13 corpus rows |
| `X17 X19 X23 X31 X47` | `p ∤ o` | Sylow / centraliser, c5111ca2 (`CgLp`-style) |
| `X29 X41 X59 X71` | `p ∤ o` (pure: `o = p` is excluded by `Cand`) | Sylow, c5111ca2 |

`hExcl'_of_split` assembles them with the `p = 3` template `commute_involution_of_threeB`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 (tbw dG zG)

/-- the element has a power conjugate to the 7B representative `zG` -/
@[expose] def SevenBPow (g : Gmat) : Prop :=
  7 ∣ orderOf g ∧ IsConj (g ^ (orderOf g / 7)) zG

/-- the residual candidates of `H_Excl′` -/
@[expose] def Cand (g : Gmat) : Prop :=
  NoInvol g ∧ ¬ SevenBPow g ∧ ¬ GoodRoot g ∧ orderOf g ≠ 27 ∧ orderOf g ≠ 29 ∧
    orderOf g ≠ 41 ∧ orderOf g ≠ 59 ∧ orderOf g ≠ 71

/-- after `3 ∤ o` has been established -/
@[expose] def XNot (p : ℕ) : Prop := ∀ g : Gmat, Cand g → ¬ 3 ∣ orderOf g → ¬ p ∣ orderOf g

theorem root_spec' {g : Gmat} {p : ℕ} (hp : p.Prime) (h : p ∣ orderOf g) :
    g ^ (orderOf g / p) ∈ Subgroup.zpowers g ∧ orderOf (g ^ (orderOf g / p)) = p ∧
      g ^ (orderOf g / p) ≠ 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have ho := orderOf_pow_orderOf_div (orderOf_pos g).ne' h
  refine ⟨Subgroup.npow_mem_zpowers _ _, ho, fun h1 => ?_⟩
  rw [h1, orderOf_one] at ho
  exact hp.one_lt.ne ho

theorem X2 : XNot 2 := by
  intro g hg _ h2
  obtain ⟨-, ho, -⟩ := root_spec' Nat.prime_two h2
  exact hg.1 _ ho (Commute.self_pow g _).symm.eq

theorem X7 : XNot 7 := by
  intro g hg _ h7
  obtain ⟨hm, ho, h1⟩ := root_spec' (by norm_num : Nat.Prime 7) h7
  rcases CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus.monsterSevenClasses
      _ ho with h | h
  · exact hg.2.2.1 ⟨_, hm, h1, Or.inr (Or.inr (Or.inr (Or.inl h.symm)))⟩
  · exact hg.2.1 ⟨h7, h⟩

theorem X11 : XNot 11 := fun g hg _ h => hg.2.2.1 (FiveBPrime.goodRoot_of_eleven_dvd g h)

/-! ### Named pieces still to be proved -/

/-- every element of order 3 is in 3A, 3C or 3B -/
@[expose] def X3root : Prop := ∀ y : Gmat, orderOf y = 3 →
  IsConj t3A y ∨ IsConj t3C y ∨ IsConj tbw y
/-- no candidate has order divisible by 9 (given `o ≠ 27` in `Cand`) -/
@[expose] def X9 : Prop := ∀ g : Gmat, Cand g → ¬ 9 ∣ orderOf g

/-- **`3 ∤ o`**: a 3B root is handled by the `p = 3` template, 3A/3C are good roots. -/
theorem not_three_dvd (hcore : ThreeBCore) (x3 : X3root) (x9 : X9) :
    ∀ g : Gmat, Cand g → ¬ 3 ∣ orderOf g := by
  intro g hg h3
  have h9 := x9 g hg
  obtain ⟨hm, ho, h1⟩ := root_spec' Nat.prime_three h3
  rcases x3 _ ho with h | h | h
  · exact hg.2.2.1 ⟨_, hm, h1, Or.inl h⟩
  · exact hg.2.2.1 ⟨_, hm, h1, Or.inr (Or.inl h)⟩
  · obtain ⟨w, hw, hc⟩ := commute_involution_of_threeB hcore (threeBInv_of_core hcore) g h3 h9
      h.symm
    exact hg.1 w hw hc

/-! ### The `p = 5` (5B) piece, conditional on the C(5B) inputs -/

/-- an element of order 5 not in 5A is conjugate to a power of `xFiveB`
(this is `L5B.H_5class_stmt`, proved by `h5class_holds` on `-L5B`) -/
@[expose] def X5root : Prop := ∀ y : Gmat, orderOf y = 5 → ¬ IsConj t5A y →
  ∃ k : ℕ, IsConj (CFSG.HardMathSupport.Dickson.I271.xFiveB ^ k) y
/-- no candidate has order divisible by 25 -/
@[expose] def X25 : Prop := ∀ g : Gmat, Cand g → ¬ 3 ∣ orderOf g → ¬ 25 ∣ orderOf g

/-- `C_C(R) ≤ R` for `R = O₅(C(xFiveB))` (C(5B) core input) -/
@[expose] def FiveBCore : Prop :=
  ∀ x : Subgroup.centralizer ({CFSG.HardMathSupport.Dickson.I271.xFiveB} : Set Gmat),
    (∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer
        ({CFSG.HardMathSupport.Dickson.I271.xFiveB} : Set Gmat)), x * r = r * x) →
      x ∈ CFSG.pCore 5 (Subgroup.centralizer
        ({CFSG.HardMathSupport.Dickson.I271.xFiveB} : Set Gmat))

/-- an involution `w ∈ C(xFiveB)` inverting `O₅(C(xFiveB)) ⧸ ⟨xFiveB⟩` (C(5B) input) -/
@[expose] def FiveBInv : Prop :=
  ∃ w : Gmat, orderOf w = 2 ∧
    w * CFSG.HardMathSupport.Dickson.I271.xFiveB =
      CFSG.HardMathSupport.Dickson.I271.xFiveB * w ∧
    ∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer
        ({CFSG.HardMathSupport.Dickson.I271.xFiveB} : Set Gmat)),
      w * (r : Gmat) * w⁻¹ * (r : Gmat) ∈
        Subgroup.zpowers CFSG.HardMathSupport.Dickson.I271.xFiveB

/-- Replace a 5B-power root by `xFiveB` itself: if `g` has `5 ∥ o` and `g^{o/5}` is conjugate to
`z ^ k`, some generator `g ^ t` of `⟨g⟩` has `(g ^ t)^{o/5}` conjugate to `z`. -/
theorem exists_gen_with_root {g z : Gmat} {k : ℕ} (hz : orderOf z = 5) (h5 : 5 ∣ orderOf g)
    (h25 : ¬ 25 ∣ orderOf g) (hk : IsConj (z ^ k) (g ^ (orderOf g / 5))) :
    ∃ t : ℕ, Nat.Coprime t (orderOf g) ∧ IsConj z ((g ^ t) ^ (orderOf g / 5)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨m, hm⟩ := h5
  have hm5 : Nat.Coprime 5 m := by
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro ⟨c, hc⟩
    exact h25 ⟨c, by rw [hm, hc]; ring⟩
  have hdiv : orderOf g / 5 = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by norm_num)
  rw [hdiv] at hk ⊢
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have := orderOf_pos g; rw [hm, h] at this; simp at this
    · exact h
  have hy5 : orderOf (g ^ m) = 5 := by
    rw [orderOf_pow_of_dvd hpos.ne' ⟨5, by rw [hm]; ring⟩, hm]
    exact Nat.mul_div_cancel 5 hpos
  have hz5 : z ^ 5 = 1 := hz ▸ pow_orderOf_eq_one z
  have hk5 : ¬ 5 ∣ k := by
    rintro ⟨c, rfl⟩
    have h1 : z ^ (5 * c) = 1 := by rw [pow_mul, hz5, one_pow]
    rw [h1, isConj_one_right] at hk
    rw [hk, orderOf_one] at hy5
    omega
  have hkc : Nat.Coprime k 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hk5).symm
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hkc (by norm_num : 1 < 5)
  have hzj : (z ^ k) ^ j = z := by
    rw [← pow_mul, ← pow_mod_orderOf, hz, hj, pow_one]
  have hj5 : j % 5 ≠ 0 := by
    intro h
    have := Nat.mul_mod k j 5
    rw [h] at this
    simp at this
    omega
  obtain ⟨t, ht5, htm⟩ := Nat.chineseRemainder hm5 j 1
  have hj5c : Nat.Coprime j 5 := by
    refine ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 ?_).symm
    intro h; exact hj5 (Nat.mod_eq_zero_of_dvd h)
  refine ⟨t, ?_, ?_⟩
  · rw [hm]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (ht5.gcd_eq).trans hj5c
    · exact (htm.gcd_eq).trans (Nat.gcd_one_left m)
  · have e : (g ^ t) ^ m = (g ^ m) ^ j := by
      rw [← pow_mul, mul_comm, pow_mul, ← pow_mod_orderOf (g ^ m) t, hy5, ht5,
        ← pow_mod_orderOf (g ^ m) j, hy5]
    rw [e]
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    refine isConj_iff.2 ⟨c, ?_⟩
    calc c * z * c⁻¹ = c * (z ^ k) ^ j * c⁻¹ := by rw [hzj]
      _ = (c * z ^ k * c⁻¹) ^ j := (conj_pow).symm
      _ = (g ^ m) ^ j := by rw [hc]

/-- **`X5` from the C(5B) inputs** (the `p = 5` instance of the p-generic template). -/
theorem X5_of (hroot : X5root) (h25 : X25) (hcore : FiveBCore) (hinv : FiveBInv)
    (hz : orderOf CFSG.HardMathSupport.Dickson.I271.xFiveB = 5) : XNot 5 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro g hg h3 h5
  have h25' := h25 g hg h3
  obtain ⟨hm, ho, h1⟩ := root_spec' (by norm_num : Nat.Prime 5) h5
  by_cases h : IsConj t5A (g ^ (orderOf g / 5))
  · exact hg.2.2.1 ⟨_, hm, h1, Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨k, hk⟩ := hroot _ ho h
  obtain ⟨t, htc, hconj⟩ := exists_gen_with_root hz h5 h25' hk
  have ho1 : orderOf (g ^ t) = orderOf g := Nat.Coprime.orderOf_pow htc.symm
  obtain ⟨w, hw, hwz, hwinv⟩ := hinv
  obtain ⟨w', hw', hc⟩ := exists_involution_commute_of_pRoot_winv (p := 5) (by norm_num)
    _ w hz hw hwz hcore hwinv (g ^ t) (by rw [ho1]; exact h5)
    (by rw [ho1]; simpa [sq] using h25') (by rw [ho1]; exact hconj.symm)
  have hpos : 1 < orderOf g := by
    obtain ⟨m, hm⟩ := h5
    have := orderOf_pos g
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [hm, h0] at this; simp at this
    · omega
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime htc hpos
  have hgs : (g ^ t) ^ s = g := by
    rw [← pow_mul, ← pow_mod_orderOf, hs, pow_one]
  have : w' * g = g * w' := by
    have hcm : Commute w' (g ^ t) := hc
    have := (hcm.pow_right s).eq
    rwa [hgs] at this
  exact hg.1 w' hw' this

/-- **Assembly.**  No candidate exists, given the named pieces and the `3B` core input. -/
theorem no_cand_of_split (hcore : ThreeBCore) (x3 : X3root) (x9 : X9)
    (x5 : XNot 5) (x13 : XNot 13) (x17 : XNot 17) (x19 : XNot 19) (x23 : XNot 23)
    (x29 : XNot 29) (x31 : XNot 31) (x41 : XNot 41) (x47 : XNot 47) (x59 : XNot 59)
    (x71 : XNot 71) : ∀ g : Gmat, ¬ Cand g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hg
  have h3 := not_three_dvd hcore x3 x9 g hg
  have hcard : Nat.card Gmat = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71 := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [CFSG.Open.monsterOrder]
  have hdvd : orderOf g ∣ 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71 := hcard ▸ orderOf_dvd_natCard g
  have c : ∀ p : ℕ, p.Prime → XNot p → Nat.Coprime (orderOf g) p := fun p hp hx =>
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (hx g hg h3)).symm
  have hcop : Nat.Coprime (orderOf g) (2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 *
      19 * 23 * 29 * 31 * 41 * 47 * 59 * 71) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Nat.Coprime.pow_right _ (c 2 Nat.prime_two X2)
    · exact Nat.Coprime.pow_right _
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
    · exact Nat.Coprime.pow_right _ (c 5 (by norm_num) x5)
    · exact Nat.Coprime.pow_right _ (c 7 (by norm_num) X7)
    · exact Nat.Coprime.pow_right _ (c 11 (by norm_num) X11)
    · exact Nat.Coprime.pow_right _ (c 13 (by norm_num) x13)
    · exact c 17 (by norm_num) x17
    · exact c 19 (by norm_num) x19
    · exact c 23 (by norm_num) x23
    · exact c 29 (by norm_num) x29
    · exact c 31 (by norm_num) x31
    · exact c 41 (by norm_num) x41
    · exact c 47 (by norm_num) x47
    · exact c 59 (by norm_num) x59
    · exact c 71 (by norm_num) x71
  have h1 : orderOf g = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  have : g = 1 := orderOf_eq_one_iff.1 h1
  exact hg.1 CFSG.AGLEmbedding.Norton.MON5_7.tG
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_tG (by rw [this]; simp)

end CFSG.LeanEval.Ore.M
