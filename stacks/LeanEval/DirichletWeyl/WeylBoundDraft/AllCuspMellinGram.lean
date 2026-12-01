module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMellinSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleCosetGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffCuspScalarMellinPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspMellinGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspMellinSeries ReflectedFourierPair OffCuspMellinMultiplier AllCuspPacketGram
open scoped ComplexConjugate FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal frequency contribution of one genuine double cusp class. -/
def frequencyTerm (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) (σ : ℝ)
    (d : Classes χ i j) (ξ : ℝ) : ℂ :=
  spectralPair g.val h.val (σ-1/2) ξ * coefficient χ i j (line σ ξ) d *
    ((Real.sqrt Real.pi:ℂ)*Gamma (line σ ξ-1/2)/Gamma (line σ ξ))

lemma integrable_frequencyTerm (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) (d : Classes χ i j) : Integrable (frequencyTerm χ i j g h σ d) := by
  obtain ⟨a,b,hgs⟩ := LogarithmicTestProfiles.compact_bounds g.property.2
  obtain ⟨e,f,hhs⟩ := LogarithmicTestProfiles.compact_bounds h.property.2
  have H := (OffCuspScalarMellinPair.integrable_spectralKernel g.val h.val g.property.1 h.property.1 hgs hhs
    (lowerLeft_nonzero χ i j d) (by linarith : 1/2<σ)).integral_prod_right
  apply (H.const_mul (EffectiveNebentypus.character χ (representative χ i j d).val)).congr
  filter_upwards [] with ξ
  simp only [OffCuspScalarMellinPair.spectralKernel,integral_const_mul,frequencyTerm,coefficient]
  rw [EisensteinKernel.integral_unitKernel (by rw [line_re]; linarith)]
  ring

lemma norm_frequencyTerm_le (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) (d : Classes χ i j) (ξ : ℝ) :
    ‖frequencyTerm χ i j g h σ d ξ‖ ≤
      ‖spectralPair g.val h.val (σ-1/2) ξ‖ * |lowerLeft χ i j d|^(-(2*σ)) *
        (∫ u : ℝ, (1+u^2)^(-σ)) := by
  have hb := norm_beta_le σ ξ
  rw [EisensteinKernel.integral_unitKernel (by rw [line_re]; linarith)] at hb
  rw [frequencyTerm,norm_mul,norm_mul,norm_coefficient,line_re]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- An absolute integral-norm majorant justifies the infinite double-coset/Fourier exchange. -/
lemma summable_integral_norm_frequencyTerm (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun d : Classes χ i j => ∫ ξ, ‖frequencyTerm χ i j g h σ d ξ‖) := by
  obtain ⟨a,b,hgs⟩ := LogarithmicTestProfiles.compact_bounds g.property.2
  obtain ⟨e,f,hhs⟩ := LogarithmicTestProfiles.compact_bounds h.property.2
  have hP := (integrable_spectralPair g.val h.val g.property.1 h.property.1 hgs hhs (σ-1/2)).norm
  apply ((summable_real_weight χ i j hσ).mul_right
    ((∫ u : ℝ, (1+u^2)^(-σ))*(∫ ξ, ‖spectralPair g.val h.val (σ-1/2) ξ‖))).of_nonneg_of_le
    (fun d=>integral_nonneg (fun ξ=>norm_nonneg _))
  intro d
  calc
    _ ≤ ∫ ξ, ‖spectralPair g.val h.val (σ-1/2) ξ‖ * |lowerLeft χ i j d|^(-(2*σ)) *
        (∫ u : ℝ, (1+u^2)^(-σ)) :=
      integral_mono (integrable_frequencyTerm χ i j g h hσ d).norm
        ((hP.mul_const _).mul_const _) (norm_frequencyTerm_le χ i j g h hσ d)
    _ = _ := by rw [integral_mul_const,integral_mul_const]; ring

/-- Exact Mellin evaluation of a genuine compact double-coset pairing. -/
theorem integral_classKernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) (d : Classes χ i j) :
    (∫ r, h.val r*classKernel χ i j g d r)=∫ ξ, frequencyTerm χ i j g h σ d ξ := by
  obtain ⟨a,b,hgs⟩ := LogarithmicTestProfiles.compact_bounds g.property.2
  obtain ⟨e,f,hhs⟩ := LogarithmicTestProfiles.compact_bounds h.property.2
  simp only [classKernel]
  simp_rw [mul_left_comm (h.val _) (EffectiveNebentypus.character χ (representative χ i j d).val)]
  rw [integral_const_mul,OffCuspScalarMellinPair.integral_kernel g.val h.val g.property.1 h.property.1
    hgs hhs (lowerLeft_nonzero χ i j d) (by linarith : 1/2<σ),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold frequencyTerm coefficient
  ring

/-- Actual compact-test off pairing on any convergent right-half-plane Mellin line. -/
theorem integral_offKernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    (∫ r, h.val r*AllCuspKernelSplit.offKernel χ i j g r)=
      ∫ ξ, spectralPair g.val h.val (σ-1/2) ξ*scattering χ i j (line σ ξ) := by
  have : Countable (Classes χ i j) := inferInstanceAs (Countable (Quotient (AllCuspDoubleCosets.relation χ i j)))
  rw [AllCuspDoubleCosetGram.integral_offKernel]
  simp_rw [integral_classKernel χ i j g h hσ]
  rw [integral_tsum_of_summable_integral_norm (integrable_frequencyTerm χ i j g h hσ)
    (summable_integral_norm_frequencyTerm χ i j g h hσ)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [frequencyTerm,tsum_mul_right,tsum_mul_left,scattering]
  ring

/-- The genuine all-cusp packet Gram equals identity plus the reflected Mellin scattering pairing. -/
theorem gram_eq (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    gram χ i j g h=(if i=j then ∫ r, h.val r*conj (g.val r) else 0)+
      ∫ ξ, spectralPair g.val h.val (σ-1/2) ξ*scattering χ j i (line σ ξ) := by
  rw [gram_split,offGram,integral_offKernel χ j i g h hσ]

end DirichletWeylBound.AllCuspMellinGram
