module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalAFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ExceptionalAFEWeight
open Complex MeasureTheory Set

/-- On every positive Mellin line the genuine exceptional weights have arbitrary power decay.
The constant is chosen after the character and real order, and is not claimed uniform at |ν|=1/2. -/
lemma exists_power_decay {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    (ν : ℝ) (hν : |ν|<1/2) {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, 0<C ∧ ∀ y : ℝ, 0<y → ‖weight χ j ν y‖≤C*y^(-c) := by
  obtain ⟨A,hA,hbound⟩ := exists_strip_majorant χ j hj ν hν
    (by norm_num : (0:ℝ)<1) hc le_rfl
  let D : ℝ := ‖(((2*Real.pi)⁻¹:ℝ):ℂ)‖*A*
    (∫ v : ℝ, GL2AFEWeight.envelope j 0 v)
  refine ⟨|D|+1,by positivity,?_⟩
  intro y hy
  have hb (v : ℝ) : ‖integrand χ j ν y (AFEWeight.line c v)‖≤
      (y^(-c)*A)*GL2AFEWeight.envelope j 0 v := by
    have he : ‖integrand χ j ν y (AFEWeight.line c v)‖=
        y^(-c)*‖integrand χ j ν 1 (AFEWeight.line c v)‖ := by
      rw [norm_integrand χ j ν hy,norm_integrand χ j ν (by norm_num)]
      simp only [Real.one_rpow,one_mul]
      ring
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound c ⟨le_rfl,le_rfl⟩ v) (Real.rpow_nonneg hy.le _)
  have hi : ‖VerticalContour.verticalIntegral (integrand χ j ν y) c‖≤
      ∫ v : ℝ, (y^(-c)*A)*GL2AFEWeight.envelope j 0 v :=
    norm_integral_le_of_norm_le ((GL2AFEWeight.integrable_envelope j 0 hj).const_mul _) (Filter.Eventually.of_forall hb)
  rw [weight_eq_line χ j hj ν hν hy hc,norm_mul]
  calc
    _ ≤ ‖(((2*Real.pi)⁻¹:ℝ):ℂ)‖*(∫ v : ℝ, (y^(-c)*A)*GL2AFEWeight.envelope j 0 v) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = D*y^(-c) := by rw [integral_const_mul]; dsimp [D]; ring
    _ ≤ (|D|+1)*y^(-c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
      linarith [le_abs_self D]

end DirichletWeylBound.ExceptionalAFEWeight
