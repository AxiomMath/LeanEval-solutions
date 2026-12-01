module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FourierProfileCalculus
open Complex Real Set
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Leibniz preserves the derivative-scale exponent, instead of multiplying two order-N losses. -/
theorem mul_jet_bound {f g : H → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B S : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hS : 0 ≤ S) (n : ℕ) (x : H)
    (hbF : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A*S^i)
    (hbG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B*S^i) :
    ‖iteratedFDeriv ℝ n (fun x => f x*g x) x‖ ≤ 2^n*A*B*S^n := by
  apply (norm_iteratedFDeriv_mul_le hf hg x (n := n) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(A*S^i)*(B*S^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbF i hin) (by positivity)) (hbG _ (Nat.sub_le _ _))
        (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(A*B*S^n) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      rw [show (n.choose i : ℝ)*(A*S^i)*(B*S^(n-i)) = (n.choose i : ℝ)*A*B*(S^i*S^(n-i)) by ring,
        ← pow_add,Nat.add_sub_of_le hin]
      ring
    _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]; ring

/-- The pure imaginary exponential has derivative norm exactly one in every order. -/
lemma iteratedDeriv_exp_I (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp (I*(x : ℂ))) x = I^n*Complex.exp (I*(x : ℂ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun x : ℝ => Complex.exp (I*(x : ℂ))) = fun x : ℝ => I^n*Complex.exp (I*(x : ℂ)) := funext ih
    rw [he]
    have hd := ((((hasDerivAt_id x).ofReal_comp).const_mul I).cexp).const_mul (I^n)
    convert hd.deriv using 1 <;> simp [pow_succ]; ring

lemma norm_iteratedFDeriv_exp_I (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun x : ℝ => Complex.exp (I*(x : ℂ))) x‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_exp_I,norm_mul,norm_pow,norm_I,one_pow,
    Complex.norm_exp_I_mul_ofReal,one_mul]

/-- Compact geometric derivative bounds for a real phase give polynomial oscillatory jets. -/
theorem exp_jet_bound {f : H → ℝ} (hf : ContDiff ℝ ∞ f) {D : ℝ} (n : ℕ) (x : H)
    (hb : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ n (fun x => Complex.exp (I*(f x : ℂ))) x‖ ≤ (n.factorial : ℝ)*D^n := by
  have he : ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (I*(x : ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have h := norm_iteratedFDeriv_comp_le he hf (n := n) (by simp) x
    (C := 1) (D := D) (fun i _ => (norm_iteratedFDeriv_exp_I i (f x)).le) hb
  simpa only [mul_one,Function.comp_def] using h

end DirichletWeylBound.FourierProfileCalculus
