module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSinhTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearRadius
open Complex Real MeasureTheory Set Filter AdmissibleShortSinhPartition
open scoped FourierTransform

/-- The fixed-support nearzero integrand retains both literal spatial sinh waves. -/
def fixedIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ)
    (m : Fin 3→ℝ) (w : ℝ) : ℂ :=
  ShortSmallCutoff.cutoff w*(original χ T Δ Y₁ Y₂ 1 X m ((R/X)*w)+
    original χ T Δ Y₁ Y₂ (-1) X m ((R/X)*w))

/-- Exact original low-r normalization, including the physical Lebesgue Jacobian R/X.
The nonlinear sinh and the two original Gaussian centers inside the amplitude stay unchanged. -/
lemma unitNear_eq_fixed {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ : ℝ)
    {X R : ℝ} (hX : 0<X) (hR : 0<R) (m : Fin 3→ℝ) :
    unitNear χ T Δ Y₁ Y₂ X R m=
      ((Δ*T*R/(2*Real.pi*X):ℝ):ℂ)*∫w : ℝ,fixedIntegrand χ T Δ Y₁ Y₂ X R m w := by
  let f : ℝ→ℂ := fun v=>near χ T Δ Y₁ Y₂ 1 X R m v+near χ T Δ Y₁ Y₂ (-1) X R m v
  have he : (fun w=>f ((R/X)*w))=fixedIntegrand χ T Δ Y₁ Y₂ X R m := by
    funext w
    dsimp only [f,near,nearCutoff,fixedIntegrand]
    have he : X*((R/X)*w)/R=w := by field_simp
    rw [he,mul_add]
  have hi := Measure.integral_comp_mul_left f (R/X)
  rw [he,abs_of_pos (inv_pos.mpr (div_pos hR hX)),Complex.real_smul] at hi
  have hi' : (∫v : ℝ,f v)=(R/X:ℝ)*(∫w : ℝ,fixedIntegrand χ T Δ Y₁ Y₂ X R m w) := by
    rw [hi,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (div_pos hR hX).ne',Complex.ofReal_one,one_mul]
  change (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*(∫v : ℝ,f v)=_
  rw [hi']
  push_cast
  ring

lemma fixed_support {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ)
    (m : Fin 3→ℝ) : Function.support (fixedIntegrand χ T Δ Y₁ Y₂ X R m)⊆Icc (-2:ℝ) 2 := by
  intro w hw
  apply ShortSmallCutoff.support_subset
  intro he
  exact hw (by simp only [fixedIntegrand,he,zero_mul])

/-- Exact agreement with the zero-frequency near partition after changing radius conventions. -/
lemma zero_near_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ R : ℝ)
    {X : ℝ} (hX : X≠0) (m : Fin 3→ℝ) :
    unitNear χ T Δ Y₁ Y₂ X R m=AdmissibleShortZeroSinhTail.near χ T Δ Y₁ Y₂ X (R/X) m := by
  unfold unitNear AdmissibleShortZeroSinhTail.near
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  have he : v/(R/X)=X*v/R := by field_simp
  simp only [near,nearCutoff,AdmissibleShortZeroSinhTail.pair,original,he,mul_add]

/-- The existing zero-frequency tail is exactly retained plus complement, with no overlap
added to the original zero residual. -/
lemma zero_tail_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (R : ℝ) (m : Fin 3→ℝ) :
    AdmissibleShortZeroSinhTail.tail χ T Δ Y₁ Y₂ X (R/X) m=
      unitRetained χ T Δ Y₁ Y₂ X R m+unitRemainder χ T Δ Y₁ Y₂ X R m := by
  have h := unit_decomposition χ hΔ hDT hY₁ hY₂ hX R m
  rw [AdmissibleShortZeroSinhTail.decomposition χ hΔ hDT hY₁ hY₂ hX (R/X) m,
    zero_near_eq χ T Δ Y₁ Y₂ R hX.ne' m] at h
  linear_combination h

/-- Genuine arbitrary saving in the original near-cutoff parameter on every zero-frequency stratum. -/
theorem exists_zero_tail_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R → (∃i,m i=0) →
      ‖unitRetained χ T Δ Y₁ Y₂ X R m+unitRemainder χ T Δ Y₁ Y₂ X R m‖≤
        (C*Δ*T/X/(1+R)^n)*ZeroFrequencySpatialScale.decay m := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroSinhTail.exists_tail_bound n
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX hR hm
  rw [←zero_tail_eq χ hΔ hDT hY₁ hY₂ hX R m]
  have h := hb χ T Δ Y₁ Y₂ X (R/X) m hΔ hDT hY₁ hY₂ hX (div_pos hR hX) hm
  simpa only [mul_div_cancel₀ R hX.ne'] using h
end DirichletWeylBound.AdmissibleShortSinhNearRadius
