module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedPairBounds
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedDoubleIntegral
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedRegularity
open TernaryThetaAffineProjectedKernelDifferential HalfPlaneRapidDecay

lemma continuous_kernel (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) : Continuous (fun p : ℍ × ℍ => kernel odd N r p.1 p.2) := by
  cases odd
  · change Continuous (fun p : ℍ × ℍ => (Fintype.card (image N) : ℂ)⁻¹ * ∑ g : image N,
      TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) (g.val r) p.1 p.2)
    exact continuous_const.mul (continuous_finsetSum _ (fun g _ =>
      TernaryThetaHalfComponentIntegrability.continuous_evenKernel _ _ (g.val r)))
  · change Continuous (fun p : ℍ × ℍ => (Fintype.card (image N) : ℂ)⁻¹ * ∑ g : image N,
      TernaryThetaHalfComponentIntegrability.oddKernel (width N) (period N) (g.val r) p.1 p.2)
    exact continuous_const.mul (continuous_finsetSum _ (fun g _ =>
      TernaryThetaHalfComponentIntegrability.continuous_oddKernel _ _ (g.val r)))

/-- The genuine two-variable density, with original full kernel and source domain. -/
def density (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    (F G : ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  star (F p.2)*((RapidPeterssonPairing.weight odd p.1 : ℂ)*star (G p.1)*kernel odd N r p.2 p.1)

lemma continuous_density (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    (F G : ℍ → ℂ) (hF : Continuous F) (hG : Continuous G) : Continuous (density odd N r F G) := by
  have hk : Continuous (fun p : ℍ × ℍ => kernel odd N r p.2 p.1) :=
    (continuous_kernel odd N r).comp (f := fun p : ℍ × ℍ => (p.2,p.1))
      (continuous_snd.prodMk continuous_fst)
  have hw : Continuous (fun p : ℍ × ℍ => (RapidPeterssonPairing.weight odd p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp ((RapidPeterssonPairing.continuous_weight odd).comp continuous_fst)
  unfold density
  exact (hF.comp continuous_snd).star.mul ((hw.mul (hG.comp continuous_fst).star).mul hk)

lemma integrable_density (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    (F G : ℍ → ℂ) (hF : Continuous F) (hdF : AllCuspDecay F) (hG : Continuous G) (hdG : Rapid G) :
    Integrable (density odd N r F G)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N))) := by
  obtain ⟨A,hA,ha⟩ := TernaryThetaAffineProjectedPairBounds.raw_bound odd N F hF hdF r
    (by norm_num : (0:ℝ) < 1/2) 0 0
  obtain ⟨B,hB,hb⟩ := hdG 1
  let : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr HyperbolicQuotient.volume_fdo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (domain N)) := isFiniteMeasure_restrict.mpr (volume_lt_top N).ne
  apply (integrable_const (A*B)).mono' (continuous_density odd N r F G hF hG).aestronglyMeasurable
  have hmem : ∀ᵐ p ∂((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N))),
      p ∈ ModularGroup.fdo ×ˢ domain N := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (ModularGroup.isOpen_fdo.measurableSet.prod (measurableSet_domain N))).mpr
    filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
    filter_upwards [ae_restrict_mem (measurableSet_domain N)] with z hz
    exact ⟨hτ,hz⟩
  filter_upwards [hmem] with p hp
  have hv := RapidPeterssonPairing.fdo_height hp.1
  have he : density odd N r F G p =
      (star (F p.2)*kernelJet odd N r p.2 0 0 (p.1.re,p.1.im))*((p.1.im:ℂ)*star (G p.1)) := by
    unfold density
    rw [mul_right_comm (RapidPeterssonPairing.weight odd p.1 : ℂ),
      TernaryThetaAffineProjectedPairBounds.weighted_kernel]
    ring
  rw [he,norm_mul,norm_mul (p.1.im:ℂ),Complex.norm_real,Real.norm_of_nonneg p.1.im_pos.le,norm_star]
  exact mul_le_mul (ha p.2 hp.2 (p.1.re,p.1.im) hv) (by simpa only [pow_one] using hb p.1 hv)
    (by positivity) hA

end DirichletWeylBound.TernaryThetaAffineProjectedDoubleIntegral
