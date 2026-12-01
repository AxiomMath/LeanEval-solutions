module

public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce
public import Mathlib.Tactic.NormNum.Prime

/-!
# L3B piece 2a: `cand_of_core` and the primes of `o(g)`

For `g, t' ∈ H0` as in `L3Bcore`: a conjugate of `g` is a `Cand`, and the prime divisors of
`orderOf g` lie in `{2, 3, 5}`.  The inputs `CgL0`, `CgL7`, `CgL11` and `CgLp p S` are hypotheses.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- the hypotheses of `L3Bcore` for a pair `(g, t')` -/
structure L3BPair (g t' : Gmat) : Prop where
  hg : g ∈ M3B.H0
  ht : t' ∈ M3B.H0
  hconj : IsConj tGmat t'
  hcomm : g * t' = t' * g
  htbw : tbw ∈ Subgroup.zpowers g
  hnH : ∀ c : Gmat, c * g * c⁻¹ ∉ HmatG
  hgr : ¬ GoodRoot g
  hnc : ¬ IsConj g (g * t')

/-- An `L3BPair` element has order divisible by `3`, since `tbw` (of order `3`) lies in `⟨g⟩`. -/
theorem three_dvd_order {g t' : Gmat} (h : L3BPair g t') : 3 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have h3 : orderOf tbw = 3 := tbCommData.orderOf_z
  rw [← h3]
  exact orderOf_dvd_of_mem_zpowers h.htbw

/-- Every `L3BPair` element is conjugate to a `CgCand` candidate. -/
theorem cand_of_pair {g t' : Gmat} (h : L3BPair g t') :
    ∃ c : Gmat, CgCand (c * g * c⁻¹) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h.hconj.symm
  -- c * t' * c⁻¹ = tGmat
  have hg1 : c * g * c⁻¹ ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm, ← hc]
    calc c * t' * c⁻¹ * (c * g * c⁻¹) = c * (t' * g) * c⁻¹ := by group
      _ = c * (g * t') * c⁻¹ := by rw [h.hcomm]
      _ = _ := by group
  refine ⟨c, hg1, fun d hd => ?_, fun hgr => ?_, ?_⟩
  · have : d * (c * g * c⁻¹) * d⁻¹ = (d * c) * g * (d * c)⁻¹ := by group
    rw [this] at hd
    exact h.hnH _ hd
  · exact h.hgr (goodRoot_conj (c := c⁻¹) (by simpa using hgr))
  · intro hcj
    apply h.hnc
    obtain ⟨d, hd⟩ := isConj_iff.mp hcj
    refine isConj_iff.2 ⟨c⁻¹ * d * c, ?_⟩
    have e1 : c * g * c⁻¹ * tGmat = c * (g * t') * c⁻¹ := by rw [← hc]; group
    rw [e1] at hd
    calc c⁻¹ * d * c * g * (c⁻¹ * d * c)⁻¹ = c⁻¹ * (d * (c * g * c⁻¹) * d⁻¹) * c := by group
      _ = c⁻¹ * (c * (g * t') * c⁻¹) * c := by rw [hd]
      _ = g * t' := by group

/-- Conjugation preserves order. -/
theorem orderOf_pair_conj (g c : Gmat) : orderOf (c * g * c⁻¹) = orderOf g := by
  have := M3B.orderOf_conj_eq c⁻¹ g
  simpa using this

/-- A prime dividing a prime is equal to it. -/
theorem dvd_atom {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).1 h

/-- A prime dividing a prime power is the base prime. -/
theorem dvd_atom_pow {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ n) : p = q :=
  dvd_atom hp hq (hp.dvd_of_dvd_pow h)

/-- A prime dividing the Monster order (up to the relevant exponents) is one of
`2,3,5,7,11,13,17,19,23,31,47`. -/
theorem prime_dvd_cases {p : ℕ} (hp : p.Prime)
    (h : p ∣ 2 ^ 42 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47)) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 31 ∨
      p = 47 := by
  simp only [hp.dvd_mul] at h
  rcases h with h | (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
      | (have e := dvd_atom_pow hp (by norm_num) h; subst e; simp)
      | (have e := dvd_atom hp (by norm_num) h; subst e; simp)

/-- **L3B piece 2a.** The primes of `o(g)` are `2, 3, 5`. -/
theorem primes_235 (h0 : CgL0) (h7 : CgL7) (h11 : CgL11) (h13 : CgLp 13 {13, 26, 104})
    (h17 : CgLp 17 {17, 34}) (h19 : CgLp 19 {19, 38}) (h23 : CgLp 23 ∅)
    (h31 : CgLp 31 {31, 62}) (h47 : CgLp 47 {47, 94}) {g t' : Gmat} (h : L3BPair g t') :
    ∀ p : ℕ, p.Prime → p ∣ orderOf g → p = 2 ∨ p = 3 ∨ p = 5 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro p hp hpo
  obtain ⟨c, hC⟩ := cand_of_pair h
  have ho := orderOf_pair_conj g c
  have h3 := three_dvd_order h
  have hdvd : orderOf (c * g * c⁻¹) ∣
      2 ^ 42 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    have := Subgroup.orderOf_dvd_natCard _ hC.1
    rw [h0] at this
    have e : 2 * monsterBabyOrder =
        2 ^ 42 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
      norm_num [monsterBabyOrder]
    rwa [e] at this
  rw [← ho] at hpo h3
  rcases prime_dvd_cases hp (hpo.trans hdvd) with e | e | e | e | e | e | e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · subst e; exact absurd hpo (h7 _ hC)
  · subst e; exact absurd hpo (h11 _ hC)
  · subst e; have := h13 _ hC hpo; simp at this; omega
  · subst e; have := h17 _ hC hpo; simp at this; omega
  · subst e; have := h19 _ hC hpo; simp at this; omega
  · subst e; have := h23 _ hC hpo; simp at this
  · subst e; have := h31 _ hC hpo; simp at this; omega
  · subst e; have := h47 _ hC hpo; simp at this; omega

end CFSG.LeanEval.Ore.M
