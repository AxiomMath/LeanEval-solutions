module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalRight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalRightLinearity
open Complex Real MeasureTheory ProductMellin AnisotropicHMellin

lemma continuous_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c) :
    Continuous (fun t : Space=>DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)) := by
  have h := (AnisotropicPrincipalRight.continuous_joint hq χ hχ hc).comp
    (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  convert h using 1
  funext t
  simp only [Function.comp_apply,shift,CubicPhaseMellin.shift]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Unweighted spectrum integrability suffices on the genuine right principal line. -/
lemma integrable {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c)
    (R : Space → ℂ) (hi : Integrable R) :
    Integrable (fun t : Space=>R t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)) := by
  obtain ⟨D,hD,hd⟩ := DualAllPrimes.exists_principal_bound (1+c) 1 (by linarith) (by norm_num)
  apply (hi.norm.mul_const (D*(q:ℝ)^(1:ℝ))).mono'
    (hi.aestronglyMeasurable.mul (continuous_principal hq χ hχ hc).aestronglyMeasurable)
  filter_upwards [] with t
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hd q hq χ hχ _ (fun i=>by simp [verticalLine])) (norm_nonneg _)

lemma add {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c)
    (R S : Space → ℂ) (hR : Integrable R) (hS : Integrable S) :
    AnisotropicPrincipalProfile.error χ (R+S) (fun _=>1+c)=
      AnisotropicPrincipalProfile.error χ R (fun _=>1+c)+AnisotropicPrincipalProfile.error χ S (fun _=>1+c) := by
  unfold AnisotropicPrincipalProfile.error
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (integrable hq χ hχ hc R hR) (integrable hq χ hχ hc S hS),mul_add]

end DirichletWeylBound.PrincipalRightLinearity
