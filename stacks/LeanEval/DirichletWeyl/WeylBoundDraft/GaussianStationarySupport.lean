module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCompactFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianStationarySupport
open Real Complex Set MeasureTheory
open AdmissibleShortFullLogGaussianPhysical AdmissibleShortResidualPhase
open StationaryCompactFrequency AdmissibleShortTransverseGeometry

/-- The actual corrected Gaussian contains the literal stationary theta factor. -/
lemma physical_zero_theta {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b : ℝ) (x : AdmissibleShortFullLogGaussianPhysical.Space)
    (hθ : StationaryFrequencyCutoff.theta (moving (stationary x) (x 1))=0) :
    physical χ j l m σ s T Δ b x=0 := by
  unfold physical AdmissibleShortFullLogGaussianBound.packet TriplePhaseParameterJets.family
  have hz (w : TriplePhaseGeometry.Vector) :
      AdmissibleShortFullLogGaussianAmplitude.amplitude χ j l m s T Δ b ((path Δ x).2,w)=0 := by
    unfold AdmissibleShortFullLogGaussianAmplitude.amplitude AdmissibleShortFullLogPacket.packetJet
    have hm : AdmissibleShortFullLogGeometry.multiplier
        (AdmissibleShortFullLogGaussianAmplitude.coordinates ((path Δ x).2,w))=0 := by
      have he : (AdmissibleShortIndependentGeometry.movingConfig
          (AdmissibleShortFullLogGaussianAmplitude.coordinates ((path Δ x).2,w)).1).1=
          moving (stationary x) (x 1) := by
        funext i
        fin_cases i <;> rfl
      simp only [AdmissibleShortFullLogGeometry.multiplier,
        AdmissibleShortIndependentGeometry.multiplier,he,hθ,ofReal_zero,zero_mul]
    rw [hm,zero_mul]
  simp_rw [hz,mul_zero]
  exact integral_zero _ _

lemma stationary_coordinates (u r₁ r₂ : ℝ) (a : Fin 3→ℝ)
    (z : AdmissibleShortTransverseGeometry.Space) (v : ℝ) :
    stationary (coordinates u r₁ r₂ a (z,v))=GaussianTransverseChart.scaled a z := by
  funext i
  fin_cases i <;> rfl

/-- Outside the fixed base box, the genuine stationary physical packet is zero on the
compact v interval and actual logarithmic support. -/
lemma physical_zero_outside {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} (ha : a∉baseBox B V)
    {z : AdmissibleShortTransverseGeometry.Space} {v : ℝ}
    (hz : InScaleBox B z) (hv : |v|≤V)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (σ s T Δ b u r₁ r₂ : ℝ) :
    physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))=0 := by
  apply physical_zero_theta
  rw [stationary_coordinates]
  exact theta_zero_of_notMem hB hV ha hz hv

/-- The exact raw retained core vanishes outside the base box, including both scalar cutoffs.
This does not assert anything about the original complementary spatial partition. -/
theorem raw_zero_outside {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} (ha : a∉baseBox B V)
    {Ψ : AdmissibleShortTransverseGeometry.Space→ℂ} {κ η : ℝ→ℂ}
    (hΨ : ∀z∈Function.support Ψ,InScaleBox B z)
    (hκ : ∀v∈Function.support κ,|v|≤V)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (P σ s T Δ b u r₁ r₂ x : ℝ)
    (z : AdmissibleShortTransverseGeometry.Space) :
    AdmissibleShortTransverseSeparation.raw χ j l m Ψ κ η P σ s T Δ b u r₁ r₂ x a z=0 := by
  by_cases hz : Ψ z=0
  · simp [AdmissibleShortTransverseSeparation.raw,hz]
  · have hi (v : ℝ) : κ v*(ShortPacketIdentity.centerPhase (-1) b v*
        physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v)))=0 := by
      by_cases hv : κ v=0
      · rw [hv,zero_mul]
      · rw [physical_zero_outside hB hV ha (hΨ z hz) (hκ v hv),mul_zero,mul_zero]
    simp only [AdmissibleShortTransverseSeparation.raw,hi,mul_zero,integral_zero]

/-- The actual compact transverse density is identically zero outside the base box. -/
theorem density_zero_outside {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} (ha : a∉baseBox B V)
    {Ψ : AdmissibleShortTransverseGeometry.Space→ℂ} {κ : ℝ→ℂ}
    (hΨ : ∀z∈Function.support Ψ,InScaleBox B z)
    (hκ : ∀v∈Function.support κ,|v|≤V)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (c σ s T Δ b u r₁ r₂ y : ℝ)
    (z : AdmissibleShortTransverseGeometry.Space) :
    AdmissibleShortTransverseTransform.density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z=0 := by
  by_cases hz : Ψ z=0
  · simp [AdmissibleShortTransverseTransform.density,hz]
  · have hi (v : ℝ) : (κ v*CoshMellinSmoothCutoff.phase c b y v)*
        physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))=0 := by
      by_cases hv : κ v=0
      · rw [hv,zero_mul,zero_mul]
      · rw [physical_zero_outside hB hV ha (hΨ z hz) (hκ v hv),mul_zero]
    simp only [AdmissibleShortTransverseTransform.density,AdmissibleShortTransverseKernel.inner,
      hi,integral_zero,mul_zero]

/-- The genuine entire transverse F is zero outside that same fixed base box. -/
theorem transform_zero_outside {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} (ha : a∉baseBox B V)
    {Ψ : AdmissibleShortTransverseGeometry.Space→ℂ} {κ : ℝ→ℂ}
    (hΨ : ∀z∈Function.support Ψ,InScaleBox B z)
    (hκ : ∀v∈Function.support κ,|v|≤V)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (η : ℝ→ℂ) (amp : ℂ)
    (P c σ s T Δ b u r₁ r₂ y : ℝ) (w : Fin 4→ℂ) :
    AdmissibleShortTransverseTransform.transform χ j l m Ψ κ η amp P c σ s T Δ b u r₁ r₂ a w y=0 := by
  simp only [AdmissibleShortTransverseTransform.transform,CompactLogMellin.transform,
    density_zero_outside hB hV ha hΨ hκ,mul_zero,integral_zero]

end DirichletWeylBound.GaussianStationarySupport
