module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOriginalRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveLogProfileTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhHSpectrum
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHProfile

/-- One of the two literal corrected shell carriers in the original normalized H profile. -/
def carrier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r b : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ) : Space 4→ℂ :=
  SinhShellOriginalSeparation.original BroadUniformLogProfile.family
    (AdmissibleShortHFullFamily.cutoffs q T M,k) χ 0 0 0 σ (-1) T Δ b
    (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
    (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)

lemma carrier_smooth {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ r b : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hr : 0<r)(hb : |b|≤T)(R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ) :
    ContDiff ℝ ∞ (carrier χ T Δ R r b M v e k σ) :=
  SinhShellOriginalRegularity.smooth _ _ χ 0 0 0 σ (by norm_num) hΔ hDT hb _ _ _ R _ hr _

lemma carrier_compact {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r b : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ) :
    HasCompactSupport (carrier χ T Δ R r b M v e k σ) :=
  BroadUniformLogProfile.family.compact.of_isClosed_subset isClosed_closure
    (SinhShellOriginalRegularity.support _ _ χ 0 0 0 σ (-1) T Δ b _ _ _ r R _ _)

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ) :
    Function.support (profile χ T Δ R r M v e k σ)⊆
      box (fun i=>PhysicalProfileDyadic.scales k i/2) (fun i=>2*PhysicalProfileDyadic.scales k i) := by
  intro x hx
  have hw : PhysicalProfileDyadic.weight k x≠0 := by
    intro he
    apply hx
    simp only [AdmissibleShortSinhHProfile.profile,he,zero_mul,Complex.ofReal_zero,mul_zero]
  apply PhysicalProfileDyadic.support_scales (fun _=>1) k
  simpa only [PhysicalProfileDyadic.packet,mul_one,Function.mem_support,ne_eq,Complex.ofReal_eq_zero] using hw

/-- Global smoothness of the literal original physical H shell follows from its exact
normalized identity and genuine positive compact support. -/
lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ r R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4) :
    ContDiff ℝ ∞ (profile χ T Δ R r M v e k σ) := by
  have hT : 0≤T := by linarith only [hΔ,hDT]
  have hp := carrier_smooth (b:=T) χ hΔ hDT hr (by simpa only [abs_of_nonneg hT] using le_refl T) R M v e k σ
  have hm := carrier_smooth (b:= -T) χ hΔ hDT hr (by simpa only [abs_neg,abs_of_nonneg hT] using le_refl T) R M v e k σ
  exact PositiveLogProfileTransport.smooth (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k)
    (contDiff_const.mul (hp.add hm)) (normalized χ hΔ hDT hσ hr hR M v e k)
    (fun i=>div_pos (PhysicalProfileDyadic.scales_pos k i) (by norm_num)) (support χ T Δ R r M v e k σ)

/-- The actual Mellin spectrum of the literal broad original H shell has exactly the original
arithmetic amplitude and the two physical shell spectra. Both dilation and carrier signs survive. -/
theorem spectrum_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ r R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)
    (ρ : Fin 4→ℝ)(t : Space 4) :
    verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t=
      amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
          CompactLogMellin.transform (carrier χ T Δ R r T M v e k σ) (verticalLine ρ t)+
         MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
          CompactLogMellin.transform (carrier χ T Δ R r (-T) M v e k σ) (verticalLine ρ t)) := by
  have hT : 0≤T := by linarith only [hΔ,hDT]
  have hi (b : ℝ)(hb : |b|≤T) : Integrable (fun z : Space 4=>Complex.exp (-∑i,verticalLine ρ t i*(z i:ℂ))*
      carrier χ T Δ R r b M v e k σ z) :=
    ((Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction (verticalLine ρ t))).mul
      (carrier_smooth χ hΔ hDT hr hb R M v e k σ).continuous).integrable_of_hasCompactSupport
        ((carrier_compact χ T Δ R r b M v e k σ).mul_left)
  have hp := hi T (by simpa only [abs_of_nonneg hT] using le_refl T)
  have hm := hi (-T) (by simpa only [abs_neg,abs_of_nonneg hT] using le_refl T)
  rw [verticalSpectrum,PositiveLogProfileTransport.mellin_eq (PhysicalProfileDyadic.scales k)
    (PhysicalProfileDyadic.scales_pos k) _ _ (normalized χ hΔ hDT hσ hr hR M v e k)]
  change MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
    CompactLogMellin.transform (fun z=>amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      (carrier χ T Δ R r T M v e k σ z+carrier χ T Δ R r (-T) M v e k σ z)) (verticalLine ρ t)=_
  unfold CompactLogMellin.transform
  simp_rw [mul_left_comm _ (amplitude χ T Δ v (PhysicalProfileDyadic.scales k)),mul_add]
  rw [integral_add (hp.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul]
  ring

end DirichletWeylBound.AdmissibleShortSinhHSpectrum
