module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PeriodicLValueGrowth
open Complex

lemma LFunction_eq_regularized (q : ℕ+) (A : ZMod q → ℂ) {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction A s=PeriodicLRegularized.regularized q A s/(s-1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hs)).mpr
  rw [PeriodicLRegularized.regularized_eq q A hs,mul_comm]

lemma exists_real_and_double_bound (q : ℕ+) (A : ZMod q → ℂ) : ∃ C : ℝ, 1≤C ∧
    (∀ x : ℝ, 0<x → x≤1 → ‖ZMod.LFunction A (1+(x:ℂ))‖≤C/x) ∧
    (∀ x t : ℝ, 0≤x → x≤1 → 1≤|t| →
      ‖ZMod.LFunction A (1+(x:ℂ)+2*I*(t:ℂ))‖≤C*(1+|t|)^2) := by
  obtain ⟨D,hD,hd⟩ := PeriodicLGrowth.exists_regularized_bound q A
  refine ⟨9*D+1,by linarith,?_,?_⟩
  · intro x hx hx1
    have hs : (1:ℂ)+x ≠ 1 := by intro he; have hr := congrArg Complex.re he; simp at hr; linarith
    have hn : ‖(1:ℂ)+x‖≤2 := by
      have h := norm_add_le (1:ℂ) (x:ℂ)
      simp [abs_of_pos hx] at h
      linarith
    rw [LFunction_eq_regularized q A hs,norm_div]
    have he : ‖(1:ℂ)+x-1‖=x := by simp [abs_of_pos hx]
    rw [he]
    apply div_le_div_of_nonneg_right _ hx.le
    calc
      _ ≤ D*(1+‖(1:ℂ)+x‖)^2 := hd _ (by simp; linarith)
      _ ≤ D*(1+2)^2 := by gcongr
      _ ≤ _ := by linarith
  · intro x t hx hx1 ht
    let s : ℂ := 1+(x:ℂ)+2*I*(t:ℂ)
    have him : 1≤‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp [s,abs_mul] at h
      linarith
    have hs : s ≠ 1 := by intro he; norm_num [he] at him
    have hn : ‖s‖≤2+2*|t| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      simp [s,abs_mul,abs_of_nonneg (by linarith : 0≤1+x)] at h
      linarith
    rw [show 1+(x:ℂ)+2*I*(t:ℂ)=s from rfl,LFunction_eq_regularized q A hs,norm_div]
    calc
      _ ≤ ‖PeriodicLRegularized.regularized q A s‖ := div_le_self (norm_nonneg _) him
      _ ≤ D*(1+‖s‖)^2 := hd _ (by simp [s]; linarith)
      _ ≤ D*(3*(1+|t|))^2 := by gcongr; linarith [abs_nonneg t]
      _ ≤ _ := by nlinarith [sq_nonneg (1+|t|)]

end DirichletWeylBound.PeriodicLValueGrowth
