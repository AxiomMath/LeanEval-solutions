module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLCauchy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PeriodicLHorizontal
open Complex

lemma quotient_sub_bound {R S a b : ℂ} (ha : 1≤‖a‖) (hb : 1≤‖b‖) :
    ‖R/a-S/b‖≤‖R-S‖+‖S‖*‖b-a‖ := by
  have ha0 : a≠0 := by intro h; norm_num [h] at ha
  have hb0 : b≠0 := by intro h; norm_num [h] at hb
  have he : R/a-S/b=(R-S)/a+S*((b-a)/(a*b)) := by field_simp; ring
  rw [he]
  calc
    _ ≤ ‖(R-S)/a‖+‖S*((b-a)/(a*b))‖ := norm_add_le _ _
    _ = ‖R-S‖/‖a‖+‖S‖*(‖b-a‖/(‖a‖*‖b‖)) := by simp only [norm_div,norm_mul]
    _ ≤ _ := by
      gcongr
      · exact div_le_self (norm_nonneg _) ha
      · exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)

lemma exists_bound (q : ℕ+) (A : ZMod q → ℂ) : ∃ D : ℝ, 1≤D ∧
    ∀ x t : ℝ, 0≤x → x≤1 → 1≤|t| →
    ‖ZMod.LFunction A (1+(x:ℂ)+I*(t:ℂ))-ZMod.LFunction A (1+I*(t:ℂ))‖
      ≤D*x*(1+|t|)^2 := by
  obtain ⟨C,hC,hc⟩ := PeriodicLGrowth.exists_regularized_bound q A
  refine ⟨148*C+1,by linarith,?_⟩
  intro x t hx hx1 ht
  let a : ℂ := x+I*(t:ℂ)
  let b : ℂ := I*(t:ℂ)
  have ha : 1≤‖a‖ := by
    have h := Complex.abs_im_le_norm a
    simp [a] at h
    linarith
  have hb : 1≤‖b‖ := by simpa [b] using ht
  have hza : 1+(x:ℂ)+I*(t:ℂ)≠1 := by
    intro h
    have he : a=0 := by dsimp [a]; linear_combination h
    norm_num [he] at ha
  have hzb : 1+I*(t:ℂ)≠1 := by
    intro h
    have he : b=0 := by dsimp [b]; linear_combination h
    norm_num [he] at hb
  have hd := PeriodicLCauchy.regularized_horizontal_bound q A hC hc hx hx1 t
  have hn : ‖(1:ℂ)+I*(t:ℂ)‖≤1+|t| := by
    simpa only [norm_one,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs] using norm_add_le (1:ℂ) (I*(t:ℂ))
  have hr : ‖PeriodicLRegularized.regularized q A (1+I*(t:ℂ))‖≤4*C*(1+|t|)^2 := by
    calc
      _ ≤ C*(1+‖(1:ℂ)+I*(t:ℂ)‖)^2 := hc _ (by simp; norm_num)
      _ ≤ C*(2*(1+|t|))^2 := by gcongr; linarith [abs_nonneg t]
      _ = _ := by ring
  have hab : ‖b-a‖=x := by
    have he : b-a=-(x:ℂ) := by dsimp [a,b]; ring
    simp [he,abs_of_nonneg hx]
  rw [PeriodicLValueGrowth.LFunction_eq_regularized q A hza,
    PeriodicLValueGrowth.LFunction_eq_regularized q A hzb]
  have he1 : 1+(x:ℂ)+I*(t:ℂ)-1=a := by dsimp [a]; ring
  have he2 : 1+I*(t:ℂ)-1=b := by dsimp [b]; ring
  rw [he1,he2]
  calc
    _ ≤ ‖PeriodicLRegularized.regularized q A (1+(x:ℂ)+I*(t:ℂ))-
      PeriodicLRegularized.regularized q A (1+I*(t:ℂ))‖+
      ‖PeriodicLRegularized.regularized q A (1+I*(t:ℂ))‖*‖b-a‖ := quotient_sub_bound ha hb
    _ ≤ 144*C*(1+|t|)^2*x+(4*C*(1+|t|)^2)*x := by rw [hab]; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hx (sq_nonneg (1+|t|))]

end DirichletWeylBound.PeriodicLHorizontal
