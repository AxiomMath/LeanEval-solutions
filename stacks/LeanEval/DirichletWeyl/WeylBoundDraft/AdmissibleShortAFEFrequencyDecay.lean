module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRadialMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAFEFrequencyDecay
open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open MultidimensionalPoisson ShortFrequencyDecay AFEParameterDecay
open scoped FourierTransform

def afeDecay (A : ℝ) (q : ℕ) (T d : ℝ) (n : DyadicSeries.Scale) : ℝ :=
  pair A T (firstScale q n) (secondScale q d n)

lemma afeDecay_eq (A : ℝ) (q : ℕ) (T d : ℝ) (n : DyadicSeries.Scale) :
    afeDecay A q T d n=(1+scales n 0/((q:ℝ)*T))^(-A)*
      (1+d^2*scales n 1*scales n 2/(((q:ℝ)*T)^2))^(-A) := by
  simp only [afeDecay,pair,factor,firstScale,secondScale,pow_one,div_div,mul_pow]

lemma afeDecay_pos (A : ℝ) {q : ℕ} [NeZero q] {T d : ℝ} (hT : 0<T) (hd : 0<d) (n : DyadicSeries.Scale) :
    0<afeDecay A q T d n := by
  obtain ⟨hY₁,hY₂⟩ := ShortUniformSeminorm.positive_scales (q:=q) hd n
  exact pair_pos A hT hY₁.le hY₂.le

/-- Genuine arbitrary-order decay with all original anisotropic physical lattice scales. -/
theorem exists_decay (A : ℝ) (hA : 0<A) (k : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀(b : Bool)(m : Fin 3 → ℤ),
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖≤
        C*Real.sqrt (volumeScale n)*Δ*(radius (argumentScale n c))^(2*k+1)*T^(k+2)*afeDecay A q T d n*
          AnisotropicRadialMass.weight (k:ℝ) 1 (ratios n c) m := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortAFEFourier.decay_bound A hA k
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b m
  have hT : 0≤T := by nlinarith
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  obtain ⟨hR,hXl,hXu⟩ := radius_bounds hX
  obtain ⟨hY₁,hY₂⟩ := ShortUniformSeminorm.positive_scales (q:=q) hd n
  rw [AdmissibleShortUniformLattice.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := hb q χ T Δ (radius (argumentScale n c)) _ _ _ hΔ hDT hR hXl hXu hY₁ hY₂ b (scale n (latticePoint 3 c⁻¹ m))
  calc
    _ ≤ Real.sqrt (volumeScale n)*(C*Δ*(radius (argumentScale n c))^(2*k+1)*T^(k+2)*pair A T (firstScale q n) (secondScale q d n)*
        (1+‖scale n (latticePoint 3 c⁻¹ m)‖)^(-(k:ℝ))) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by
      have he : scale n (latticePoint 3 c⁻¹ m)=AnisotropicRadialMass.point (ratios n c) m := by
        ext i
        simp only [scale_apply,latticePoint_apply,AnisotropicRadialMass.point,ratios]
        ring
      rw [he]
      simp only [AnisotropicRadialMass.weight,div_one,afeDecay]
      ring

end DirichletWeylBound.AdmissibleShortAFEFrequencyDecay
