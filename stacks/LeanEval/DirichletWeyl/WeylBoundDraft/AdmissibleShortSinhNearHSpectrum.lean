module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveLogProfileTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearHSpectrum
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open scoped ContDiff
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearCompactIdentity

/-- One original spatial cosine sign, with both Gaussian centers retained internally. -/
def carrier {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R L s : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) : Space 4→ℂ :=
  AdmissibleShortSinhNearCompactProfile.profile χ T Δ (DyadicRescale.firstScale q v.2)
    (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2) s (center q v.2 (PhysicalProfileDyadic.scales k)) R
    (cubicScale q e (PhysicalProfileDyadic.scales k)) L
    (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k)))
    (AdmissibleShortHFullFamily.cutoffs q T M,k)

lemma carrier_smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (R L s : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    ContDiff ℝ ∞ (carrier χ T Δ R L s M v e k) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  exact AdmissibleShortSinhNearCompactProfile.smooth_profile χ hΔ hDT h1 h2 s _ R _ L _ _

lemma carrier_compact {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R L s : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    HasCompactSupport (carrier χ T Δ R L s M v e k) :=
  HasCompactSupport.of_support_subset_isCompact (ProductMellin.isCompact_box _ _)
    (AdmissibleShortSinhNearCompactProfile.support_profile χ T Δ _ _ s _ R _ L _ _)

lemma support {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    Function.support (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k)⊆
      box (fun i=>PhysicalProfileDyadic.scales k i/2) (fun i=>2*PhysicalProfileDyadic.scales k i) := by
  intro x hx
  have hw : PhysicalProfileDyadic.weight k x≠0 := by
    intro he
    exact hx (by simp only [AdmissibleShortSinhNearHProfile.low,AdmissibleShortSinhNearHProfile.piece,
      he,zero_mul,Complex.ofReal_zero,mul_zero])
  apply PhysicalProfileDyadic.support_scales (fun _=>1) k
  simpa only [PhysicalProfileDyadic.packet,mul_one,Function.mem_support,ne_eq,Complex.ofReal_eq_zero] using hw

/-- Global smoothness of the actual low H profile, via exact normalized compact synthesis. -/
lemma smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hR : 0<R) (L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    ContDiff ℝ ∞ (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) :=
  PositiveLogProfileTransport.smooth (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k)
    (contDiff_const.mul ((carrier_smooth χ hΔ hDT R L 1 M v e k).add
      (carrier_smooth χ hΔ hDT R L (-1) M v e k)))
    (normalized χ hΔ hDT hR L M v e k)
    (fun i=>div_pos (PhysicalProfileDyadic.scales_pos k i) (by norm_num)) (support χ T Δ R L M v e k)

/-- Exact Mellin spectrum of the original low H profile, with all four physical dilations
and every arithmetic/Lebesgue normalization retained. -/
theorem spectrum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hR : 0<R) (L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4)
    (ρ : Fin 4→ℝ) (t : Space 4) :
    verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t=
      AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)*
        (MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
          CompactLogMellin.transform (carrier χ T Δ R L 1 M v e k) (verticalLine ρ t)+
         MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
          CompactLogMellin.transform (carrier χ T Δ R L (-1) M v e k) (verticalLine ρ t)) := by
  have hi (s : ℝ) : Integrable (fun z : Space 4=>Complex.exp (-∑i,verticalLine ρ t i*(z i:ℂ))*
      carrier χ T Δ R L s M v e k z) :=
    ((Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction (verticalLine ρ t))).mul
      (carrier_smooth χ hΔ hDT R L s M v e k).continuous).integrable_of_hasCompactSupport
        ((carrier_compact χ T Δ R L s M v e k).mul_left)
  rw [verticalSpectrum,PositiveLogProfileTransport.mellin_eq (PhysicalProfileDyadic.scales k)
    (PhysicalProfileDyadic.scales_pos k) _ _ (normalized χ hΔ hDT hR L M v e k)]
  change MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
    CompactLogMellin.transform (fun z=>AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)*
      (carrier χ T Δ R L 1 M v e k z+carrier χ T Δ R L (-1) M v e k z)) (verticalLine ρ t)=_
  unfold CompactLogMellin.transform
  simp_rw [mul_left_comm _ (AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)),mul_add]
  rw [integral_add ((hi 1).const_mul _) ((hi (-1)).const_mul _),integral_const_mul,integral_const_mul]
  ring
end DirichletWeylBound.AdmissibleShortSinhNearHSpectrum
