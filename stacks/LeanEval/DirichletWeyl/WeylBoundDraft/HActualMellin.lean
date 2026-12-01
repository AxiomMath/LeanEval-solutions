module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HSeriesMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedPoissonMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointModulusMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HActualMellin

open Complex Real MeasureTheory HOctantPoisson ProductMellin GlobalHSeries
open scoped ContDiff FourierTransform

abbrev Space := HSeriesMellin.Space

def frequency (v : Index) : PositiveFrequency := ![v.1.1,v.1.2,v.2.1]

def realSigns (e : Signs) : Fin 3 → ℝ := fun i => SignedPoissonMellin.sign (e i)

def phaseSign (e : Signs) : ℝ := realSigns e 0*realSigns e 1*realSigns e 2

theorem signedFrequency_point (q : ℕ) (e : Signs) (v : Index) :
    JointModulusFourier.signedFrequency q (realSigns e) (HSeriesMellin.point v) =
      MultidimensionalPoisson.latticePoint 3 (((q*v.2.2.val:ℕ):ℝ)⁻¹) (octant e (frequency v)) := by
  rw [← SignedPoissonMellin.signedPoint_point]
  ext i
  fin_cases i <;>
    simp [JointModulusFourier.signedFrequency,HSeriesMellin.point,SignedPoissonMellin.signedPoint,
      SignedPoissonMellin.point,frequency,realSigns,div_eq_mul_inv,mul_comm]

theorem cubicPhase_point (q : ℕ) (β : ℝ) (e : Signs) (v : Index) :
    JointModulusMellin.cubicPhase q (β*phaseSign e) (HSeriesMellin.point v) =
      SignedPoissonMellin.phase β ((q*v.2.2.val:ℕ):ℝ) e (SignedPoissonMellin.point (frequency v)) := by
  unfold JointModulusMellin.cubicPhase SignedPoissonMellin.phase
  simp only [HSeriesMellin.point,SignedPoissonMellin.point,frequency,phaseSign,realSigns]
  push_cast
  congr 1
  ring

theorem modulus_point (q : ℕ) (v : Index) :
    (q : ℝ) * HSeriesMellin.point v 3 = ((q*v.2.2.val:ℕ):ℝ) := by
  simp [HSeriesMellin.point]

variable {q : ℕ} [NeZero q]

def plusWeight (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) : Space → ℂ :=
  JointModulusMellin.plusWeight χ T d k (realSigns e) (phaseSign e) ψ

def minusWeight (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) : Space → ℂ :=
  JointModulusMellin.minusWeight χ T d k (realSigns e) (-phaseSign e) ψ

/-- A literal original plus-octant term at the positive complementary modulus v4. -/
def sampledPlus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) (v : Index) : ℂ :=
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  (ψ (HSeriesMellin.point v):ℂ)*plusTerm (r := v.2.2.val) χ T d k e (frequency v)

def sampledMinus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) (v : Index) : ℂ :=
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  (ψ (HSeriesMellin.point v):ℂ)*minusTerm (r := v.2.2.val) χ T d k e (frequency v)

/-- Exact sampled coefficient identification: both the H sign and cubic phase match the
original Poisson sum, with no unsampled real-modulus arithmetic. -/
theorem sampledPlus_eq (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) (v : Index) :
    sampledPlus χ T d k e ψ v =
      HSeriesMellin.weightedTerm χ (signProduct q e) (plusWeight χ T d k e ψ) v := by
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  have hp := cubicPhase_point q 1 e v
  rw [one_mul,SignedPoissonMellin.phase_plus_point] at hp
  simp only [sampledPlus,plusTerm,HSeriesMellin.weightedTerm,
    plusWeight,JointModulusMellin.plusWeight,JointModulusFourier.fourPlus]
  rw [hp,signedFrequency_point]
  rw [modulus_point]
  change (ψ (HSeriesMellin.point v):ℂ) *
    (HSeriesMellin.coefficient χ (signProduct q e) v * _ * _) =
      HSeriesMellin.coefficient χ (signProduct q e) v *
        ((ψ (HSeriesMellin.point v):ℂ) * (_ * _))
  ring

theorem sampledMinus_eq (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space → ℝ) (v : Index) :
    sampledMinus χ T d k e ψ v =
      HSeriesMellin.weightedTerm χ (-(signProduct q e)) (minusWeight χ T d k e ψ) v := by
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  have hp := cubicPhase_point q (-1) e v
  rw [neg_one_mul,SignedPoissonMellin.phase_minus_point] at hp
  simp only [sampledMinus,minusTerm,HSeriesMellin.weightedTerm,
    minusWeight,JointModulusMellin.minusWeight,JointModulusFourier.fourMinus]
  rw [hp,signedFrequency_point]
  rw [modulus_point]
  change (ψ (HSeriesMellin.point v):ℂ) *
    (HSeriesMellin.coefficient χ (-(signProduct q e)) v * _ * _) =
      HSeriesMellin.coefficient χ (-(signProduct q e)) v *
        ((ψ (HSeriesMellin.point v):ℂ) * (_ * _))
  ring

/-- Genuine four-variable initial-line Mellin identity for the original phase-weighted plus
Poisson terms, including the actual complementary-modulus variable. -/
theorem plus_sum_eq_principal_nonprincipal (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    (∑' v : Index, sampledPlus χ T d k e ψ v) = ((2*π:ℝ)^4:ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum (plusWeight χ T d k e ψ) σ t *
        (DualAllPrimes.principal χ (verticalLine σ t) +
          SignedHDual.nonprincipal χ (signProduct q e) (verticalLine σ t)) := by
  simp_rw [sampledPlus_eq]
  exact HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ _
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) σ hσ

theorem minus_sum_eq_principal_nonprincipal (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    (∑' v : Index, sampledMinus χ T d k e ψ v) = ((2*π:ℝ)^4:ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum (minusWeight χ T d k e ψ) σ t *
        (DualAllPrimes.principal χ (verticalLine σ t) +
          SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine σ t)) := by
  simp_rw [sampledMinus_eq]
  exact HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ _
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) σ hσ

theorem summable_norm_sampledPlus (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Summable (fun v : Index => ‖sampledPlus χ T d k e ψ v‖) := by
  simp_rw [sampledPlus_eq]
  exact HSeriesMellin.summable_norm_weightedTerm χ _
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) σ hσ

theorem summable_norm_sampledMinus (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Summable (fun v : Index => ‖sampledMinus χ T d k e ψ v‖) := by
  simp_rw [sampledMinus_eq]
  exact HSeriesMellin.summable_norm_weightedTerm χ _
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) σ hσ

/-- The actual plus initial-line Mellin expression is absolutely integrable. -/
theorem integrable_plus_principal_nonprincipal (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space => verticalSpectrum (plusWeight χ T d k e ψ) σ t *
      (DualAllPrimes.principal χ (verticalLine σ t) +
        SignedHDual.nonprincipal χ (signProduct q e) (verticalLine σ t))) := by
  exact HSeriesMellin.integrable_principal_nonprincipal χ _
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) σ hσ

/-- The actual minus initial-line Mellin expression is absolutely integrable. -/
theorem integrable_minus_principal_nonprincipal (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space => verticalSpectrum (minusWeight χ T d k e ψ) σ t *
      (DualAllPrimes.principal χ (verticalLine σ t) +
        SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine σ t))) := by
  exact HSeriesMellin.integrable_principal_nonprincipal χ _
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) σ hσ

end DirichletWeylBound.HActualMellin
