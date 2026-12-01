module

public import LeanEval.Ore.Lie.GaussAbstract.Avoid
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Avoidance for Frobenius-twisted parameters

For `u` in a field `F` consider `P(u, u^q, …, u^{q^{k-1}})` with `P` a nonzero multivariate polynomial
whose degree in each variable is `< q`.  The substitution `X_i ↦ X^{q^i}` is injective on such
polynomials (base-`q` digits), so this is a nonzero univariate polynomial of degree
`≤ ∑ degreeOf i P * q^i`.  Hence a finite family of such polynomials with total univariate degree `< |F|`
has a common good parameter `u`.
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

open Polynomial

theorem digit_inj (q : ℕ) (hq : 1 < q) :
    ∀ (k : ℕ) (f g : Fin k → ℕ), (∀ i, f i < q) → (∀ i, g i < q) →
      ∑ i, f i * q ^ (i : ℕ) = ∑ i, g i * q ^ (i : ℕ) → f = g := by
  intro k
  induction k with
  | zero => intro f g _ _ _; funext i; exact i.elim0
  | succ k ih =>
    intro f g hf hg h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    have e1 : ∀ f : Fin (k + 1) → ℕ, ∑ i : Fin k, f i.succ * q ^ ((i : ℕ) + 1) =
        q * ∑ i : Fin k, f i.succ * q ^ (i : ℕ) := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1 f, e1 g] at h
    have hq0 : 0 < q := by omega
    have h0 : f 0 = g 0 := by
      have a1 := congrArg (· % q) h
      simp only [Nat.add_mul_mod_self_left] at a1
      rwa [Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at a1
    rw [h0] at h
    have h1 : ∑ i : Fin k, f i.succ * q ^ (i : ℕ) = ∑ i : Fin k, g i.succ * q ^ (i : ℕ) := by
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hq0 this
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _) h1
    funext i
    refine Fin.cases h0 (fun i => congrFun this i) i

variable {F : Type*} [Field F]

/-- Substitute `X_i ↦ X^(q^i)`. -/
@[expose] noncomputable def frobSubst (q k : ℕ) (P : MvPolynomial (Fin k) F) : F[X] :=
  MvPolynomial.aeval (fun i : Fin k => (Polynomial.X : F[X]) ^ (q ^ (i : ℕ))) P

theorem eval_frobSubst (q k : ℕ) (P : MvPolynomial (Fin k) F) (u : F) :
    (frobSubst q k P).eval u = MvPolynomial.eval (fun i : Fin k => u ^ (q ^ (i : ℕ))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [frobSubst]
  | add p r hp hr =>
    simp only [frobSubst, map_add, Polynomial.eval_add] at hp hr ⊢; rw [hp, hr]
  | mul_X p i hp =>
    simp only [frobSubst, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_pow,
      Polynomial.eval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]

theorem frobSubst_monomial (q k : ℕ) (m : Fin k →₀ ℕ) (c : F) :
    frobSubst q k (MvPolynomial.monomial m c) =
      Polynomial.C c * Polynomial.X ^ (∑ i, m i * q ^ (i : ℕ)) := by
  simp only [frobSubst, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finsupp.prod_fintype _ _ (fun i => by simp)]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

theorem frobSubst_eq_sum (q k : ℕ) (P : MvPolynomial (Fin k) F) :
    frobSubst q k P = ∑ m ∈ P.support, Polynomial.C (P.coeff m) *
      Polynomial.X ^ (∑ i, m i * q ^ (i : ℕ)) := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [frobSubst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact frobSubst_monomial q k m _

theorem frobSubst_ne_zero (q k : ℕ) (hq : 1 < q) (P : MvPolynomial (Fin k) F) (hP : P ≠ 0)
    (hdeg : ∀ i, MvPolynomial.degreeOf i P < q) : frobSubst q k P ≠ 0 := by
  classical
  obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.2 hP
  have hlt : ∀ m ∈ P.support, ∀ i, m i < q := fun m hm i =>
    (MvPolynomial.degreeOf_lt_iff (by omega)).1 (hdeg i) m hm
  intro h0
  have hc := congrArg (fun f => f.coeff (∑ i, m0 i * q ^ (i : ℕ))) h0
  simp only [frobSubst_eq_sum, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m0] at hc
  · simp only [if_true, mul_one] at hc
    exact (MvPolynomial.mem_support_iff.1 hm0) hc
  · intro m hm hne
    have : ¬ (∑ i, m0 i * q ^ (i : ℕ)) = ∑ i, m i * q ^ (i : ℕ) := fun he => hne (by
      have := digit_inj q hq k (fun i => m i) (fun i => m0 i) (hlt m hm) (hlt m0 hm0) he.symm
      exact Finsupp.ext fun i => congrFun this i)
    simp [this]
  · intro h; exact absurd hm0 h

theorem natDegree_frobSubst_le (q k : ℕ) (P : MvPolynomial (Fin k) F) :
    (frobSubst q k P).natDegree ≤ ∑ i, MvPolynomial.degreeOf i P * q ^ (i : ℕ) := by
  rw [frobSubst_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_right _ (MvPolynomial.monomial_le_degreeOf i hm)

/-- Common good parameter for a finite family of Frobenius-twisted polynomial conditions. -/
theorem exists_good_param [Finite F] (q k : ℕ) (hq : 1 < q) {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin k) F) (hne : ∀ i ∈ s, P i ≠ 0)
    (hdeg : ∀ i ∈ s, ∀ j, MvPolynomial.degreeOf j (P i) < q)
    (hbound : (∑ i ∈ s, ∑ j, MvPolynomial.degreeOf j (P i) * q ^ (j : ℕ)) < Nat.card F) :
    ∃ u : F, ∀ i ∈ s, MvPolynomial.eval (fun j : Fin k => u ^ (q ^ (j : ℕ))) (P i) ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_common_nonroot s (fun i => frobSubst q k (P i))
    (fun i hi => frobSubst_ne_zero q k hq _ (hne i hi) (hdeg i hi))
    ((Finset.sum_le_sum fun i _ => natDegree_frobSubst_le q k (P i)).trans_lt hbound)
  exact ⟨u, fun i hi => by rw [← eval_frobSubst]; exact hu i hi⟩

end CFSG.LeanEval.Ore.GaussAbstract
