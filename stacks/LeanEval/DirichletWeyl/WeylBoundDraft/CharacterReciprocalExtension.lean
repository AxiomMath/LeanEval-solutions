module
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CharacterReciprocalExtension
open Classical Complex
variable (q : ℕ) [NeZero q]

/-- The genuine reciprocal, with the principal-character value filled at its simple pole. -/
def value (ψ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  if ψ=1 then (w-1)/DirichletCharacter.LFunctionTrivChar₁ q w else (ψ.LFunction w)⁻¹

lemma value_eq (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : w≠1) :
    value q ψ w=(ψ.LFunction w)⁻¹ := by
  unfold value
  split_ifs with hψ
  · subst ψ
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hw]
    change (w-1)/((w-1)*(1:DirichletCharacter ℂ q).LFunction w)=_
    rw [div_mul_eq_div_div,div_self (sub_ne_zero.mpr hw),one_div]
  · rfl

lemma trivial_denominator_ne_zero {w : ℂ} (hw : 1≤w.re) :
    DirichletCharacter.LFunctionTrivChar₁ q w≠0 := by
  by_cases h1 : w=1
  · subst w
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      ((1:DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re (.inr h1) hw)

lemma analyticAt_value (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : 1≤w.re) :
    AnalyticAt ℂ (value q ψ) w := by
  unfold value
  by_cases hψ : ψ=1
  · simp only [hψ,ite_true]
    exact (analyticAt_id.sub analyticAt_const).div
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt w)
      (trivial_denominator_ne_zero q hw)
  · simp only [hψ,ite_false]
    exact ((DirichletCharacter.differentiable_LFunction hψ).analyticAt w).inv
      (ψ.LFunction_ne_zero_of_one_le_re (.inl hψ) hw)

lemma principal_one : value q 1 1=0 := by simp [value]

end DirichletWeylBound.CharacterReciprocalExtension
