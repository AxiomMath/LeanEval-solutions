module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num

/-! # Generic lemmas for `TypeU/Small*` (node `pw-lie-u`, small ranks)

* a unipotent `g` of a matrix group over a field of characteristic `p` with `(g-1)^3 = 0` satisfies
  `g^{p²} = 1`;
* a `σ`-fixed scalar `λ` of order prime to `q` with `λ² ≠ 1` exists in `F` once `|Fix σ|` is large. -/

public section

namespace NikolovSegal.PowerWidth

open Matrix

theorem pow_prime_sq_eq_one_of_nilp {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (g : GL ι F) (h : ((g : Matrix ι ι F) - 1) ^ 3 = 0) :
    g ^ (p ^ 2) = 1 := by
  apply Units.ext
  have h1 : ((g : Matrix ι ι F)) = 1 + ((g : Matrix ι ι F) - 1) := by abel
  rw [Units.val_pow_eq_pow_val, h1, add_pow_char_pow_of_commute (R := Matrix ι ι F) p 2
    (Commute.one_left _)]
  have h3 : ((g : Matrix ι ι F) - 1) ^ (p ^ 2) = 0 := by
    have : 3 ≤ p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
    exact pow_eq_zero_of_le this h
  simp [h3]

/-- A power-prime-order element is a `q`-th power (`p ∤ q`), in the group `G` with `x^(p²) = 1`. -/
theorem isPowProd_one_of_pow_sq {G : Type*} [Group G] {q p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    {x : G} (hx : x ^ (p ^ 2) = 1) : IsPowProd q 1 x :=
  isPowProd_one_of_pow_prime_pow (a := 2) hp hpq hx

/-- Existence of a fixed scalar of order prime to `q`. `σ x = x ^ (p^f)` is the Frobenius power. -/
theorem exists_fixed_scalar {K : Type*} [Field K] [Fintype K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = (p ^ f) ^ 2) {q Ksc : ℕ} (hq : 0 < q) (hpq : p ∣ q)
    (H : ∀ p f : ℕ, p.Prime → p ∣ q → Ksc < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ 2 < e)
    (hKsc : Ksc < p ^ f) :
    ∃ l : Kˣ, l.1 ^ (p ^ f) = l.1 ∧ Nat.Coprime (orderOf l) q ∧ (l : K) ^ 2 ≠ 1 := by
  obtain ⟨e, he, hecop, he2⟩ := H p f Fact.out hpq hKsc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = (p ^ f) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hK]
  have hpf2 : 2 ≤ p ^ f := by
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    rw [hK] at h1
    by_contra h0
    push Not at h0
    have : p ^ f ≤ 1 := by omega
    nlinarith
  have hdiv : p ^ f - 1 ∣ orderOf g := by
    rw [hord]
    refine ⟨p ^ f + 1, ?_⟩
    obtain ⟨c, hc⟩ : ∃ c, p ^ f = c + 1 := ⟨p ^ f - 1, by omega⟩
    rw [hc]; simp only [Nat.add_sub_cancel]; ring_nf; omega
  have hedvd : e ∣ orderOf g := he.trans hdiv
  obtain ⟨k, hk⟩ := hedvd
  have hepos : 0 < e := by omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : orderOf g = 0 := by simpa using hk
    rw [hord] at this
    have h4 : 4 ≤ (p ^ f) ^ 2 := by nlinarith
    omega
  have hordk : orderOf (g ^ k) = e := by
    rw [orderOf_pow_of_dvd hk0 ⟨e, by rw [hk]; ring⟩, hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
  refine ⟨g ^ k, ?_, by rw [hordk]; exact hecop, ?_⟩
  · have h1 : (g ^ k) ^ (p ^ f - 1) = 1 := by
      obtain ⟨c, hc⟩ := he
      rw [hc, pow_mul, ← hordk, pow_orderOf_eq_one, one_pow]
    have h2 : (g ^ k) ^ (p ^ f) = g ^ k := by
      have : p ^ f = (p ^ f - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, h1, one_mul]
    simpa using congrArg Units.val h2
  · intro h
    have h1 : (g ^ k) ^ 2 = 1 := Units.ext (by simpa using h)
    have h2 : orderOf (g ^ k) ∣ 2 := orderOf_dvd_of_pow_eq_one h1
    rw [hordk] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega

end NikolovSegal.PowerWidth
