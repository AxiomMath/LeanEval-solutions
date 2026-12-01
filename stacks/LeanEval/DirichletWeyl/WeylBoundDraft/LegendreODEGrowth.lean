module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalGronwallBound

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LegendreODEGrowth
open Complex
open scoped ContDiff

lemma second_bound {f : ℝ→ℂ} {L s : ℝ}
    (hode : ((1+s^2:ℝ):ℂ)*deriv (deriv f) s+(2*s:ℂ)*deriv f s+(L:ℂ)*f s=0) :
    ‖deriv (deriv f) s‖≤(1+|L|)*‖(f s,deriv f s)‖ := by
  have hK : 0<1+s^2 := by positivity
  have hcoef : |2*s|≤1+s^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [sq_nonneg (|s|-1),sq_abs s]
  have heq : ((1+s^2:ℝ):ℂ)*deriv (deriv f) s= -((2*s:ℂ)*deriv f s+(L:ℂ)*f s) := by
    linear_combination hode
  have H : (1+s^2)*‖deriv (deriv f) s‖≤
      (1+s^2)*(1+|L|)*‖(f s,deriv f s)‖ := by
    calc
      _=‖((1+s^2:ℝ):ℂ)*deriv (deriv f) s‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
      _=‖(2*s:ℂ)*deriv f s+(L:ℂ)*f s‖ := by rw [heq,norm_neg]
      _≤‖(2*s:ℂ)*deriv f s‖+‖(L:ℂ)*f s‖ := norm_add_le _ _
      _=|2*s| *‖deriv f s‖+|L| *‖f s‖ := by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
        congr 2
        simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _≤(1+s^2)*‖(f s,deriv f s)‖+((1+s^2)*|L|)*‖(f s,deriv f s)‖ := by
        apply add_le_add
        · exact mul_le_mul hcoef (norm_snd_le (f s,deriv f s)) (norm_nonneg _) hK.le
        · apply mul_le_mul _ (norm_fst_le (f s,deriv f s)) (norm_nonneg _) (by positivity)
          nlinarith [abs_nonneg L,sq_nonneg s]
      _=(1+s^2)*(1+|L|)*‖(f s,deriv f s)‖ := by ring
  nlinarith

/-- Every smooth solution of the actual angular Maass equation has global exponential growth control. -/
lemma bound {f : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ)
    (hode : ∀s : ℝ,((1+s^2:ℝ):ℂ)*deriv (deriv f) s+(2*s:ℂ)*deriv f s+(L:ℂ)*f s=0)
    (s : ℝ) :
    ‖(f s,deriv f s)‖≤‖(f 0,deriv f 0)‖*Real.exp ((2+|L|)*|s|) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hd (x : ℝ) : HasDerivAt (fun t=>(f t,deriv f t))
      (deriv f x,deriv (deriv f) x) x :=
    ((hf.differentiable (by simp) x).hasDerivAt).prodMk ((hf'.differentiable (by simp) x).hasDerivAt)
  apply GlobalGronwallBound.bound hd _ s
  intro x
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (f x,deriv f x)).trans (le_mul_of_one_le_left (norm_nonneg _) (by have := abs_nonneg L;linarith))
  · exact (second_bound (hode x)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma eq_zero_of_initial_zero {f : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ)
    (hode : ∀s : ℝ,((1+s^2:ℝ):ℂ)*deriv (deriv f) s+(2*s:ℂ)*deriv f s+(L:ℂ)*f s=0)
    (hf0 : f 0=0) (hdf0 : deriv f 0=0) : f=0 := by
  funext s
  have H := bound hf L hode s
  rw [hf0,hdf0,show ((0:ℂ),(0:ℂ))=0 from rfl,norm_zero,zero_mul] at H
  have hz : ‖f s‖≤0 := (norm_fst_le _).trans H
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

end DirichletWeylBound.LegendreODEGrowth
