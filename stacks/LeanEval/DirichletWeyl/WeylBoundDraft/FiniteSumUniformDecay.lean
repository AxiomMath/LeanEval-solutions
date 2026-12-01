module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteSumUniformDecay

lemma bound {ι : Type*} [Fintype ι] (w : ι→ℂ) (f : ι→ℝ→ℝ→ℂ)
    {C c : ℝ} (hC : 0<C)
    (hf : ∀a x y,1≤y → ‖f a x y‖≤C*Real.exp (-c*y)) :
    ∃B : ℝ,0<B ∧ ∀x y,1≤y → ‖∑a,w a*f a x y‖≤B*Real.exp (-c*y) := by
  let S : ℝ := ∑a,‖w a‖
  have hS : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨S*C+1,by positivity,fun x y hy=>?_⟩
  calc
    _≤∑a,‖w a‖*‖f a x y‖ := (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    _≤∑a,‖w a‖*(C*Real.exp (-c*y)) :=
      Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hf a x y hy) (norm_nonneg _))
    _=(S*C)*Real.exp (-c*y) := by rw [←Finset.sum_mul];ring
    _≤(S*C+1)*Real.exp (-c*y) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end DirichletWeylBound.FiniteSumUniformDecay
