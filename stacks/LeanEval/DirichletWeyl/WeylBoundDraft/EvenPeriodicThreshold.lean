module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenPeriodicReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLRegularized
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProjectedMassAtZero
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EvenPeriodicThreshold
open Classical Complex ZMod Filter Set Topology

lemma gammaReal_ne_zero_near {s : ℂ} (hs : -(1:ℝ)<s.re) (hs0 : s ≠ 0) : Gammaℝ s ≠ 0 := by
  intro hz
  obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hz
  rcases Nat.eq_zero_or_pos n with h0 | hp
  · apply hs0
    simp [h0] at hn
    exact hn
  · have hr := congrArg Complex.re hn
    simp at hr
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hp
    linarith

lemma gammaReal_analytic_one : AnalyticAt ℂ Gammaℝ (1:ℂ) := by
  have h := (differentiable_Gammaℝ_inv.analyticAt 1).inv (by simp)
  change AnalyticAt ℂ (fun s=>((Gammaℝ s)⁻¹)⁻¹) 1 at h
  simpa only [inv_inv] using h

lemma dft_sum_zero (q : ℕ+) (A : ZMod q → ℂ) (hA0 : A 0=0) : ∑ j : ZMod q,ZMod.dft A j=0 := by
  rw [←ZMod.dft_apply_zero,ZMod.dft_dft]
  simp [hA0]

def factor (q : ℕ+) (w : ℂ) : ℂ := (q:ℂ)^(1-w)*Gammaℝ (2-w)/Gammaℝ w

def quotient (q : ℕ+) (A : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  (Gammaℝ (w-1)/Gammaℝ w)*ZMod.LFunction A (w-1)/ψ.LFunction w

/-- Actual analytic extension at the threshold, separated only by the genuine principal character. -/
def extension (q : ℕ+) (A : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  if ψ=1 then -factor q w*PeriodicLRegularized.regularized q (ZMod.dft A) (2-w)/
    DirichletCharacter.LFunctionTrivChar₁ q w
  else factor q w*ZMod.LFunction (ZMod.dft A) (2-w)/ψ.LFunction w

lemma analyticAt_factor (q : ℕ+) : AnalyticAt ℂ (factor q) (1:ℂ) := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hp := ((differentiable_id.const_sub (1:ℂ)).const_cpow (Or.inl hq)).analyticAt (1:ℂ)
  have hg : AnalyticAt ℂ (fun w : ℂ=>Gammaℝ (2-w)) 1 := by
    have hg0 : AnalyticAt ℂ Gammaℝ (2-(1:ℂ)) := by simpa only [show (2:ℂ)-1=1 by ring] using gammaReal_analytic_one
    exact hg0.comp (f:=fun w : ℂ=>2-w) (analyticAt_const.sub analyticAt_id)
  exact (hp.mul hg).div gammaReal_analytic_one (by simp)

lemma analyticAt_extension (q : ℕ+) (A : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (hA0 : ψ ≠ 1 → A 0=0) : AnalyticAt ℂ (extension q A ψ) (1:ℂ) := by
  unfold extension
  by_cases hψ : ψ=1
  · simp only [hψ,ite_true]
    apply AnalyticAt.div
    · exact (analyticAt_factor q).neg.mul
        (((PeriodicLRegularized.differentiable_regularized q (ZMod.dft A)).analyticAt (2-(1:ℂ))).comp
          (f:=fun w : ℂ=>2-w) (analyticAt_const.sub analyticAt_id))
    · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [hψ,ite_false]
    apply AnalyticAt.div
    · exact (analyticAt_factor q).mul
        ((ZMod.differentiable_LFunction_of_sum_zero (dft_sum_zero q A (hA0 hψ))).analyticAt (2-(1:ℂ)) |>.comp
          (f:=fun w : ℂ=>2-w) (analyticAt_const.sub analyticAt_id))
    · exact (DirichletCharacter.differentiable_LFunction hψ).analyticAt 1
    · exact ψ.LFunction_apply_one_ne_zero hψ

lemma quotient_reflected (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A)
    (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : 1/2<w.re ∧ w.re<3/2) (hw1 : w ≠ 1) :
    quotient q A ψ w=factor q w*ZMod.LFunction (ZMod.dft A) (2-w)/ψ.LFunction w := by
  have hw0 : w-1 ≠ 0 := sub_ne_zero.mpr hw1
  have hn : Gammaℝ (w-1) ≠ 0 := gammaReal_ne_zero_near (by simp; linarith [hw.1]) hw0
  have h2 : 0<(2-w).re := by simp; linarith [hw.2]
  have h20 : 2-w ≠ 0 := by intro he; simp [he] at h2
  have h21 : 2-w ≠ 1 := by intro he; apply hw1; linear_combination -he
  have hAeq := (eq_div_iff hn).mp (ZMod.LFunction_eq_completed_div_gammaFactor_even hA (w-1) (.inl hw0))
  have hDeq := (eq_div_iff (Gammaℝ_ne_zero_of_re_pos h2)).mp
    (ZMod.LFunction_eq_completed_div_gammaFactor_even (ZMod.dft_even_iff.mpr hA) (2-w) (.inl h20))
  have he := ZMod.completedLFunction_one_sub_even hA (2-w) (.inl h20) (.inl h21)
  rw [show 1-(2-w)=w-1 by ring,show (2-w)-1=1-w by ring,←hAeq,←hDeq] at he
  unfold quotient factor
  calc
    _ = (ZMod.LFunction A (w-1)*Gammaℝ (w-1))/Gammaℝ w/ψ.LFunction w := by ring
    _ = _ := by rw [he]; ring

lemma quotient_eq_extension (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A)
    (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : 1/2<w.re ∧ w.re<3/2) (hw1 : w ≠ 1) :
    quotient q A ψ w=extension q A ψ w := by
  rw [quotient_reflected q A hA ψ hw hw1,extension]
  split_ifs with hψ
  · have h21 : 2-w ≠ 1 := by intro he; apply hw1; linear_combination -he
    rw [PeriodicLRegularized.regularized_eq q _ h21,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hw1]
    simp only [show 2-w-1=-(w-1) by ring]
    subst ψ
    change factor q w*ZMod.LFunction (ZMod.dft A) (2-w)/DirichletCharacter.LFunctionTrivChar q w=_
    by_cases hd : DirichletCharacter.LFunctionTrivChar q w=0
    · simp [hd]
    · field_simp [hd,sub_ne_zero.mpr hw1]
  · rfl

lemma quotient_germ (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A) (ψ : DirichletCharacter ℂ q) :
    quotient q A ψ =ᶠ[𝓝[≠] (1:ℂ)] extension q A ψ := by
  have hn : ∀ᶠ w : ℂ in 𝓝 (1:ℂ), 1/2<w.re ∧ w.re<3/2 :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw1
  exact quotient_eq_extension q A hA ψ hw hw1

end DirichletWeylBound.EvenPeriodicThreshold
