module
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedConvexSequence

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CoreEnergyBound
variable {E H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma norm_iterate_le (T : H →L[ℂ] H) (n : ℕ) (x : H) :
    ‖T^[n] x‖ ≤ ‖T‖^n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ ‖T‖ * ‖T^[n] x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖^n * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- Green's identity, genuine core covariance, and bounded symmetry give the actual
energy norm bound on the core, without any maximal-domain assumption. -/
theorem gradient_le (v l : E → H) (g : E → K) (U : E → E) (T : H →L[ℂ] H)
    (hT : T.toLinearMap.IsSymmetric)
    (hv : ∀ x, v (U x) = T (v x)) (hl : ∀ x, l (U x) = T (l x))
    (hgreen : ∀ x y, inner ℂ (g x) (g y) = inner ℂ (v x) (l y)) (x : E) :
    ‖g (U x)‖ ≤ ‖T‖ * ‖g x‖ := by
  have henergy (x y : E) : inner ℂ (g (U x)) (g y) = inner ℂ (g x) (g (U y)) := by
    rw [hgreen, hgreen, hv, hl]
    exact hT _ _
  have hi (f : E → H) (hf : ∀ x, f (U x) = T (f x)) (n : ℕ) :
      f (U^[n] x) = T^[n] (f x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', hf, ih]
  let a : ℕ → ℝ := fun n => ‖g (U^[n] x)‖^2
  have ha (n : ℕ) : 0 ≤ a n := sq_nonneg _
  have hb (n : ℕ) : a n ≤ (‖v x‖ * ‖l x‖) * (‖T‖^2)^n := by
    calc
      a n = ‖inner ℂ (g (U^[n] x)) (g (U^[n] x))‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [a]
      _ = ‖inner ℂ (T^[n] (v x)) (T^[n] (l x))‖ := by rw [hgreen, hi v hv, hi l hl]
      _ ≤ ‖T^[n] (v x)‖ * ‖T^[n] (l x)‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖^n * ‖v x‖) * (‖T‖^n * ‖l x‖) :=
        mul_le_mul (norm_iterate_le T n _) (norm_iterate_le T n _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]; ring
  have hc (n : ℕ) : a (n+1)^2 ≤ a n * a (n+2) := by
    have he : inner ℂ (g (U^[n+1] x)) (g (U^[n+1] x)) =
        inner ℂ (g (U^[n] x)) (g (U^[n+2] x)) := by
      simpa only [Function.iterate_succ_apply'] using henergy (U^[n] x) (U^[n+1] x)
    have hb : a (n+1) ≤ ‖g (U^[n] x)‖ * ‖g (U^[n+2] x)‖ := by
      calc
        a (n+1) = ‖inner ℂ (g (U^[n+1] x)) (g (U^[n+1] x))‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [a]
        _ = _ := congrArg norm he
        _ ≤ _ := norm_inner_le_norm _ _
    have hh := (sq_le_sq₀ (ha (n+1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
    simpa only [a, mul_pow] using hh
  have h := BoundedConvexSequence.first_le_of_logConvex a ha
    (‖v x‖ * ‖l x‖) (‖T‖^2) (sq_nonneg _) hb hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [a, Function.iterate_one, Function.iterate_zero, id_eq, mul_pow] using h

end DirichletWeylBound.CoreEnergyBound
