module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPoleRegularizedColumn

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCriticalColumnRegularity
open Complex AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma critical_ne_one (t : ℝ) : ((1/2:ℂ)+(t:ℂ)*I)≠1 := by
  intro h
  have H := congrArg Complex.re h
  norm_num at H

lemma column_eq (j : SingularCusp χ) (z : UpperHalfPlane) (t : ℝ) :
    AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)=
      AllCuspPoleRegularizedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)/(((1/2:ℂ)+(t:ℂ)*I)-1) := by
  rw [AllCuspPoleRegularizedColumn.column_eq χ j z (critical_ne_one t)]
  exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr (critical_ne_one t))).symm

lemma continuous (j : SingularCusp χ) (z : UpperHalfPlane) :
    Continuous (fun t : ℝ=>AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)) := by
  simp_rw [column_eq]
  apply Continuous.div _ (by fun_prop) (fun t=>sub_ne_zero.mpr (critical_ne_one t))
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (AllCuspPoleRegularizedColumn.analyticAt_column χ j z (s:=(1/2:ℂ)+(t:ℂ)*I)
    (by simp)).continuousAt.comp (f:=fun u : ℝ=>(1/2:ℂ)+(u:ℂ)*I) (x:=t) (by fun_prop)

lemma bound (j : SingularCusp χ) (z : UpperHalfPlane) :
    ∃C : ℝ,0≤C ∧ ∀t : ℝ,‖AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)‖≤
      C*((1+|t|)^14*Real.exp (Real.pi*|t|)) := by
  obtain ⟨C,hC,hb⟩ := AllCuspPoleRegularizedColumn.strip_bound χ j (K:={z}) isCompact_singleton
  refine ⟨2*C,by positivity,?_⟩
  intro t
  have hd : (1/2:ℝ)≤‖((1/2:ℂ)+(t:ℂ)*I)-1‖ := by
    have H := Complex.abs_re_le_norm (((1/2:ℂ)+(t:ℂ)*I)-1)
    norm_num at H
    exact H
  rw [column_eq,norm_div]
  have hb' : ‖AllCuspPoleRegularizedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*I)‖≤C*((1+|t|)^14*Real.exp (Real.pi*|t|)) := by
    simpa [mul_assoc] using hb z (by simp) ((1/2:ℂ)+(t:ℂ)*I) (by simp) (by norm_num)
  apply (div_le_div₀ (by positivity) hb' (by norm_num : (0:ℝ)<1/2) hd).trans_eq
  ring

end DirichletWeylBound.AllCuspCriticalColumnRegularity
