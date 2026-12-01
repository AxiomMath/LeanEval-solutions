module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- **p′-trick (arithmetic core).** If `(n)_5 ∣ A` then removing the `p`-part, the product
`(n-1)(n-2)(n-3)(n-4)` is at most `p^{v_p(120)}` times the `p′`-part of `A`.
(`p^{v_p 120}` is `8, 3, 5, 1` for `p = 2, 3, 5, ≥ 7`.) -/
theorem four_descFactorial_le_pPart {n A p : ℕ} (hp : p.Prime) (hn : 5 ≤ n) (hA : 0 < A)
    (hd : n.descFactorial 5 ∣ A) :
    (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤
      p ^ (120).factorization p * (A / p ^ A.factorization p) := by
  have hdesc : n.descFactorial 5 = n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  have hdesc2 : n.descFactorial 5 = 120 * n.choose 5 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  have hCpos : 0 < n.choose 5 := Nat.choose_pos hn
  have hm : n.descFactorial 5 ≠ 0 := by rw [hdesc2]; positivity
  have hnpos : 0 < n := by omega
  -- ordCompl divisibility
  have hdvd : n.descFactorial 5 / p ^ (n.descFactorial 5).factorization p ∣
      A / p ^ A.factorization p :=
    Nat.ordCompl_dvd_ordCompl_of_dvd hd p
  have hle : n.descFactorial 5 / p ^ (n.descFactorial 5).factorization p ≤
      A / p ^ A.factorization p := Nat.le_of_dvd (Nat.ordCompl_pos p hA.ne') hdvd
  have hsplit : p ^ (n.descFactorial 5).factorization p *
      (n.descFactorial 5 / p ^ (n.descFactorial 5).factorization p) = n.descFactorial 5 :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hfac : (n.descFactorial 5).factorization p =
      (120).factorization p + (n.choose 5).factorization p := by
    rw [hdesc2, Nat.factorization_mul (by norm_num) hCpos.ne']
    simp
  have hlog : p ^ (n.choose 5).factorization p ≤ n :=
    (Nat.pow_le_pow_right hp.pos (Nat.factorization_choose_le_log)).trans
      (Nat.pow_log_le_self p hnpos.ne')
  have hsplit' : (p ^ (120).factorization p * p ^ (n.choose 5).factorization p) *
      (n.descFactorial 5 / p ^ (n.descFactorial 5).factorization p) = n.descFactorial 5 := by
    rw [← pow_add, ← hfac]; exact hsplit
  have key : n.descFactorial 5 ≤ p ^ (120).factorization p * n *
      (A / p ^ A.factorization p) := by
    refine le_trans (le_of_eq hsplit'.symm) (le_trans (Nat.mul_le_mul_left _ hle) ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
  rw [hdesc] at key
  have : n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) ≤
      n * (p ^ (120).factorization p * (A / p ^ A.factorization p)) := by
    calc _ ≤ _ := key
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hnpos

end CFSG.Applications.LeanEval.FiveTransitive
