module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhSymmetry
open AdmissibleShortSinhPartition

lemma amplitude_even {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ) :
    AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ (-v)=
      AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v := by
  funext u
  simp only [AdmissibleShortSpatialAmplitude.amplitude,AdmissibleShortCoshAmplitude.amplitude,
    mul_neg,Real.cos_neg]

lemma original_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    original χ T Δ Y₁ Y₂ s X m (-v)=original χ T Δ Y₁ Y₂ (-s) X m v := by
  unfold original TriplePhaseIntegral.integral
  rw [amplitude_even,Real.sinh_neg]
  have he : s*(X* -Real.sinh v)=(-s)*(X*Real.sinh v) := by ring
  rw [he]

lemma nearCutoff_even (X R v : ℝ) : nearCutoff X R (-v)=nearCutoff X R v := by
  unfold nearCutoff ShortSmallCutoff.cutoff
  rw [mul_neg,neg_div,ShortSmallCutoff.bump.neg]

lemma theta_neg (s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : theta s X m (-v)=theta (-s) X m v := by
  unfold theta
  congr 2
  funext i
  simp only [StationaryComplementGeometry.parameters,Real.sinh_neg,mul_neg,div_neg,neg_mul,neg_div]

lemma near_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    near χ T Δ Y₁ Y₂ s X R m (-v)=near χ T Δ Y₁ Y₂ (-s) X R m v := by
  rw [near,near,nearCutoff_even,original_neg]

lemma retained_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    retained χ T Δ Y₁ Y₂ s X R m (-v)=retained χ T Δ Y₁ Y₂ (-s) X R m v := by
  rw [retained,retained,nearCutoff_even,theta_neg,original_neg]

lemma remainder_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    remainder χ T Δ Y₁ Y₂ s X R m (-v)=remainder χ T Δ Y₁ Y₂ (-s) X R m v := by
  rw [remainder,remainder,original_neg,near_neg,retained_neg]

/-- The full retained MINUS transform is exactly twice its positive half-line,
with BOTH original cosine signs. The separate nearzero and complement terms are unchanged. -/
theorem unitRetained_half {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(X R : ℝ)(m : Fin 3→ℝ) :
    unitRetained χ T Δ Y₁ Y₂ X R m=(Δ:ℂ)*(T:ℂ)/(Real.pi:ℂ)*∫v in Ioi (0:ℝ),
      retained χ T Δ Y₁ Y₂ 1 X R m v+retained χ T Δ Y₁ Y₂ (-1) X R m v := by
  let f : ℝ→ℂ := fun v=>retained χ T Δ Y₁ Y₂ 1 X R m v+retained χ T Δ Y₁ Y₂ (-1) X R m v
  have he : ∀v,f (-v)=f v := by
    intro v
    simp only [f,retained_neg,neg_neg]
    ring
  have hi : Integrable f := (integrable_retained χ hΔ hDT hY₁ hY₂ 1 X R m).add
    (integrable_retained χ hΔ hDT hY₁ hY₂ (-1) X R m)
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero,show (fun v=>f (-v))=f from funext he] at hn
  have hfull := intervalIntegral.integral_Iic_add_Ioi (b:=0) hi.integrableOn hi.integrableOn
  rw [←hn] at hfull
  change (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*(∫v : ℝ,f v)=_
  rw [←hfull]
  change _=(Δ:ℂ)*(T:ℂ)/(Real.pi:ℂ)*(∫v in Ioi (0:ℝ),f v)
  ring

end DirichletWeylBound.AdmissibleShortSinhSymmetry
