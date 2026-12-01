module
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryGaussianLattice
open Real Matrix

def real (v : Fin 3→ℤ) : Fin 3→ℝ := fun i => (v i:ℝ)

lemma integer_gaussian {c : ℝ} (hc : 0<c) (k : ℕ) :
    Summable (fun n : ℤ => |(n:ℝ)|^k*Real.exp (-c*(n:ℝ)^2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos hc Real.pi_pos) k
  have he (n : ℤ) : -Real.pi*((c/Real.pi)*(n:ℝ)^2-2*0*|(n:ℝ)|)= -c*(n:ℝ)^2 := by
    field_simp
    ring
  simpa only [Int.cast_abs,he] using h

lemma triple_injective : Function.Injective (fun v : Fin 3→ℤ => (v 0,v 1,v 2)) := by
  intro v w h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun p : ℤ×ℤ×ℤ => p.2.1) h
  · exact congrArg (fun p : ℤ×ℤ×ℤ => p.2.2) h

lemma separated {c : ℝ} (hc : 0<c) (k0 k1 k2 : ℕ) :
    Summable (fun v : Fin 3→ℤ =>
      (|(v 0:ℝ)|^k0*Real.exp (-c*(v 0:ℝ)^2))*
      ((|(v 1:ℝ)|^k1*Real.exp (-c*(v 1:ℝ)^2))*(|(v 2:ℝ)|^k2*Real.exp (-c*(v 2:ℝ)^2)))) := by
  let f (k : ℕ) (n : ℤ) := |(n:ℝ)|^k*Real.exp (-c*(n:ℝ)^2)
  have hn (k : ℕ) (n : ℤ) : 0≤f k n :=
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have h1 : Summable (fun p : ℤ×ℤ => f k1 p.1*f k2 p.2) :=
    Summable.mul_of_nonneg (f:=f k1) (g:=f k2)
      (integer_gaussian hc k1) (integer_gaussian hc k2) (hn k1) (hn k2)
  have h0 : Summable (fun p : ℤ×ℤ×ℤ => f k0 p.1*(f k1 p.2.1*f k2 p.2.2)) :=
    Summable.mul_of_nonneg (f:=f k0) (g:=fun p : ℤ×ℤ => f k1 p.1*f k2 p.2)
      (integer_gaussian hc k0) h1
      (hn k0) (fun n => mul_nonneg (hn k1 n.1) (hn k2 n.2))
  exact h0.comp_injective (i:=fun v : Fin 3→ℤ => (v 0,v 1,v 2)) triple_injective

lemma sum_sq_le (v : Fin 3→ℤ) : (v 0:ℝ)^2+(v 1:ℝ)^2+(v 2:ℝ)^2≤3*‖real v‖^2 := by
  have h (i : Fin 3) : (v i:ℝ)^2≤‖real v‖^2 := by
    have h := norm_le_pi_norm (real v) i
    simpa only [real,Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [h 0,h 1,h 2]

lemma norm_pow_le (v : Fin 3→ℤ) (k : ℕ) :
    ‖real v‖^k≤|(v 0:ℝ)|^k+|(v 1:ℝ)|^k+|(v 2:ℝ)|^k := by
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm (real v)).1
  simp only [real,Real.norm_eq_abs] at hi
  rw [←hi]
  fin_cases i <;> dsimp <;> nlinarith [pow_nonneg (abs_nonneg (v 0:ℝ)) k,
    pow_nonneg (abs_nonneg (v 1:ℝ)) k,pow_nonneg (abs_nonneg (v 2:ℝ)) k]

/-- Every polynomial power times the genuine ternary lattice Gaussian is summable. -/
lemma polynomial_gaussian {c : ℝ} (hc : 0<c) (k : ℕ) :
    Summable (fun v : Fin 3→ℤ => ‖real v‖^k*Real.exp (-c*‖real v‖^2)) := by
  have hc3 : 0<c/3 := by positivity
  have hs := ((separated hc3 k 0 0).add (separated hc3 0 k 0)).add (separated hc3 0 0 k)
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro v
  have he : Real.exp (-c*‖real v‖^2)≤
      Real.exp (-(c/3)*((v 0:ℝ)^2+(v 1:ℝ)^2+(v 2:ℝ)^2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (sum_sq_le v) hc.le]
  calc
    _ ≤ (|(v 0:ℝ)|^k+|(v 1:ℝ)|^k+|(v 2:ℝ)|^k)*
        Real.exp (-(c/3)*((v 0:ℝ)^2+(v 1:ℝ)^2+(v 2:ℝ)^2)) :=
      mul_le_mul (norm_pow_le v k) he (by positivity) (by positivity)
    _ = _ := by
      simp only [pow_zero,one_mul]
      rw [mul_add,mul_add,Real.exp_add,Real.exp_add]
      ring

lemma gaussian {c : ℝ} (hc : 0<c) : Summable (fun v : Fin 3→ℤ => Real.exp (-c*‖real v‖^2)) := by
  simpa only [pow_zero,one_mul] using polynomial_gaussian hc 0

end DirichletWeylBound.TernaryGaussianLattice
