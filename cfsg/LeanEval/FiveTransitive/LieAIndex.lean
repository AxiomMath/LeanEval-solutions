module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Index
public import LeanEval.FiveTransitive.PattonSL
public import LeanEval.FiveTransitive.PattonSmall

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Patton

theorem two_mul_le_pow (e : ℕ) (he : 1 ≤ e) : 2 * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- **(b') The small-`d` semiregular case.** For `d = r + 2 ∈ {3, 4}`, a subgroup `H` of `PSL(d,q)`,
`q = p^e`, of index `m ≥ 81` for which `V` is semiregular on the cosets cannot have
`m (q - 1) < q^d - q` if `(m)_5` divides `2e · |SL(d,q)|` (the order bound times the outer
automorphism bound).  Then `m = q^(d-1)` and the `p'`-part of `(m-1)(m-2)(m-3)(m-4)` is too large. -/
theorem psl_small_semiregular_false (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) {F : Type} [Field F] [Fintype F]
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) (hH : H ≠ ⊤)
    (hsr : SemiregularV (pslPull H)) (h81 : 81 ≤ H.index)
    (hlt : H.index * (Fintype.card F - 1) < Fintype.card F ^ (r + 2) - Fintype.card F)
    (p e : ℕ) (hp : p.Prime) (he1 : 1 ≤ e) (hF : Fintype.card F = p ^ e)
    (hdvd : H.index.descFactorial 5 ∣ 2 * e *
      (Fintype.card F ^ ((r + 1) * (r + 2) / 2) *
        ∏ i ∈ Finset.Icc 2 (r + 2), (Fintype.card F ^ i - 1))) : False := by
  have hm : H.index = Fintype.card F ^ (r + 1) := by
    rw [← pslPull_index] at hlt ⊢
    exact index_eq_of_semiregular hsr hlt
  have hq2 : 2 * e ≤ Fintype.card F := by
    rw [hF]
    exact (two_mul_le_pow e he1).trans (Nat.pow_le_pow_left hp.two_le e)
  generalize Fintype.card F = q at *
  rw [hm] at hdvd h81
  interval_cases r
  · have h81' : 81 ≤ q ^ 2 := by simpa using h81
    have hq9 : 9 ≤ q := by
      by_contra h
      have : q ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    rw [show Finset.Icc 2 3 = {2, 3} from by decide, Finset.prod_pair (by norm_num)] at hdvd
    simp only [show (1 + 1) * (1 + 2) / 2 = 3 from rfl] at hdvd
    exact arith_d3 q e hq9 hq2 he1 (by simpa [mul_assoc] using hdvd)
  · have h81' : 81 ≤ q ^ 3 := by simpa using h81
    have hq5 : 5 ≤ q := by
      by_contra h
      have : q ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    rw [show Finset.Icc 2 4 = {2, 3, 4} from by decide, Finset.prod_insert (by decide),
      Finset.prod_pair (by norm_num)] at hdvd
    simp only [show (2 + 1) * (2 + 2) / 2 = 6 from rfl] at hdvd
    refine arith_d4 q e hq5 hq2 he1 ?_ ?_
    · intro h5
      subst h5
      exact ((Nat.Prime.pow_eq_iff Nat.prime_five).mp hF.symm).2
    · have : q ^ 6 * (2 * e * ((q ^ 2 - 1) * ((q ^ 3 - 1) * (q ^ 4 - 1)))) =
          2 * e * (q ^ 6 * ((q ^ 2 - 1) * ((q ^ 3 - 1) * (q ^ 4 - 1)))) := by ring
      rw [this]
      simpa [mul_assoc] using hdvd

/-- **(b) weak Patton bound for `PSL(d,q)`, `d = r + 2 ≥ 3`**, for subgroups of index `≥ 81` whose index
satisfies the order divisibility `(m)_5 ∣ 2e · q^(d(d-1)/2) ∏_{i=2}^d (q^i - 1)`:
`q^d - q ≤ m (q - 1)`. -/
theorem psl_index_ge_weak' (r : ℕ) (hr : 1 ≤ r) {F : Type} [Field F] [Fintype F]
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) (hH : H ≠ ⊤)
    (h81 : 81 ≤ H.index) (p e : ℕ) (hp : p.Prime) (he1 : 1 ≤ e) (hF : Fintype.card F = p ^ e)
    (hdvd : H.index.descFactorial 5 ∣ 2 * e *
      (Fintype.card F ^ ((r + 1) * (r + 2) / 2) *
        ∏ i ∈ Finset.Icc 2 (r + 2), (Fintype.card F ^ i - 1))) :
    Fintype.card F ^ (r + 2) - Fintype.card F ≤ H.index * (Fintype.card F - 1) := by
  by_cases h3 : 3 ≤ r
  · exact psl_index_ge_weak h3 H hH
  · rcases psl_index_ge_or_semiregular hr H hH with h | h
    · exact h
    · by_contra hlt
      exact psl_small_semiregular_false r hr (by omega) H hH h h81 (Nat.lt_of_not_le hlt)
        p e hp he1 hF hdvd

end CFSG.Applications.LeanEval.FiveTransitive
