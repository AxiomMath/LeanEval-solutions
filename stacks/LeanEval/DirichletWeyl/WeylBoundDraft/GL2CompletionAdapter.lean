module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaUncompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.GeneralGL2Kernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GL2CompletionAdapter
open Complex
variable {q : ℕ} [NeZero q]

/-- Genuine inverse-gamma uncompletion reconstructs the given completion on the positive half-plane. -/
theorem recomplete (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ) {s : ℂ} (hs : 0<s.re) :
    GeneralGL2AFE.completed χ t (GL2GammaUncompletion.uncomplete χ t Λ) s=Λ s := by
  have hp := gammaFactor_ne_zero_of_re_pos χ (s := s+I*t) (by simpa using hs)
  have hm := gammaFactor_ne_zero_of_re_pos χ (s := s-I*t) (by simpa using hs)
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hqs : (q:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  unfold GeneralGL2AFE.completed GL2GammaUncompletion.uncomplete
  rw [Complex.cpow_neg]
  field_simp

/-- Cancellation identifies the uncompleted function wherever a genuine completed formula is known. -/
theorem uncomplete_of_completed (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ L : ℂ → ℂ)
    {s : ℂ} (hs : 0<s.re) (h : Λ s=GeneralGL2AFE.completed χ t L s) :
    GL2GammaUncompletion.uncomplete χ t Λ s=L s := by
  have hp := gammaFactor_ne_zero_of_re_pos χ (s := s+I*t) (by simpa using hs)
  have hm := gammaFactor_ne_zero_of_re_pos χ (s := s-I*t) (by simpa using hs)
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hqs : (q:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  unfold GL2GammaUncompletion.uncomplete
  rw [h,GeneralGL2AFE.completed,Complex.cpow_neg]
  field_simp

/-- A scalar normalization of a true entire Mellin completion remains entire. -/
theorem differentiable_scale (c : ℂ) {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) :
    Differentiable ℂ (fun s => c*Λ s) := hΛ.const_mul c

/-- Scalar normalization preserves the actual positive functional equation. -/
theorem functional_equation_scale (c : ℂ) {Λ : ℂ → ℂ} (hFE : ∀ s : ℂ, Λ (1-s)=Λ s) :
    ∀ s : ℂ, c*Λ (1-s)=c*Λ s := fun s => congrArg (c*·) (hFE s)

/-- Actual boundedness on strips implies precisely the growth input used by the cubic AFE. -/
theorem growth_of_strip_bound {Λ : ℂ → ℂ}
    (hΛ : ∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖Λ s‖≤C) :
    GeneralGL2AFE.VerticalExponentialGrowth Λ := by
  intro a b
  obtain ⟨C,hC,hb⟩ := hΛ a b
  exact ⟨C,0,hC,le_rfl,fun s ha hb' => by simpa using hb s ha hb'⟩

/-- A fixed nonzero or zero scalar preserves genuine strip boundedness without any uniformity assertion. -/
theorem strip_bound_scale (c : ℂ) {Λ : ℂ → ℂ}
    (hΛ : ∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖Λ s‖≤C) :
    ∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖c*Λ s‖≤C := by
  intro a b
  obtain ⟨C,hC,hb⟩ := hΛ a b
  refine ⟨(‖c‖+1)*C,by positivity,?_⟩
  intro s ha hb'
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb s ha hb') (norm_nonneg c)).trans
    (mul_le_mul_of_nonneg_right (by linarith : ‖c‖≤‖c‖+1) hC.le)

end DirichletWeylBound.GL2CompletionAdapter
