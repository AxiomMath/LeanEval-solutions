module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOrbitPeriods
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCompactAdjoint
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaPrincipalDomain
open TernaryThetaCuspPairing TernaryThetaDomainPairing

/-- The weight in the Petersson pairing for the frozen holomorphic weight-half convention. -/
def weight (τ : ℍ) : ℝ := Real.sqrt τ.im

lemma weight_pos (τ : ℍ) : 0 < weight τ := Real.sqrt_pos.mpr τ.im_pos
lemma continuous_weight : Continuous weight := Real.continuous_sqrt.comp UpperHalfPlane.continuous_im

/-- Literal compact-target theta Gram kernel, retaining both sqrt(v) theta factors. -/
def gramKernel (N : ℕ) (r s : Residues N) (K : Set ℍ) (z w : ℍ) : ℂ :=
  ∫ τ in K, (weight τ:ℂ)*normalized N r z τ*star (normalized N s w τ)

/-- The original noncompact source variables remain unrestricted inside their true domain. -/
def triple (N : ℕ) (F G : ℍ → ℂ) (r s : Residues N) (p : ℍ × (ℍ × ℍ)) : ℂ :=
  (weight p.1:ℂ)*pairing N F r p.2.1 p.1*star (pairing N G s p.2.2 p.1)

lemma continuous_triple (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F)
    (hG : Continuous G) (r s : Residues N) : Continuous (triple N F G r s) :=
  ((Complex.continuous_ofReal.comp (continuous_weight.comp continuous_fst)).mul
    ((continuous_pairing N F hF r).comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).mul
    (((continuous_pairing N G hG s).comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).star)

lemma integrable_triple (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F)
    (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    (r s : Residues N) {K : Set ℍ} (hK : IsCompact K) :
    Integrable (triple N F G r s)
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N)))) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (domain N)) := isFiniteMeasure_restrict.mpr (volume_lt_top N).ne
  obtain ⟨A,hA,ha⟩ := domain_bound N F hF r hdF hK
  obtain ⟨B,hB,hb⟩ := domain_bound N G hG s hdG hK
  obtain ⟨C,hc⟩ := (hK.image continuous_weight).bddAbove
  apply (integrable_const (max C 0*A*B)).mono' (continuous_triple N F G hF hG r s).aestronglyMeasurable
  have hmem : ∀ᵐ p ∂((volume.restrict K).prod ((volume.restrict (domain N)).prod
      (volume.restrict (domain N)))), p ∈ K ×ˢ (domain N ×ˢ domain N) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.measurableSet.prod
      ((measurableSet_domain N).prod (measurableSet_domain N)))).mpr
    filter_upwards [ae_restrict_mem hK.measurableSet] with τ hτ
    simp only [Set.mem_prod,hτ,true_and]
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((measurableSet_domain N).prod (measurableSet_domain N))).mpr
    filter_upwards [ae_restrict_mem (measurableSet_domain N)] with z hz
    filter_upwards [ae_restrict_mem (measurableSet_domain N)] with w hw
    exact ⟨hz,hw⟩
  filter_upwards [hmem] with p hp
  dsimp only [triple]
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos p.1)]
  exact mul_le_mul (mul_le_mul ((hc ⟨p.1,hp.1,rfl⟩).trans (le_max_left _ _))
    (ha _ hp.2.1 _ hp.1) (norm_nonneg _) (le_max_right _ _))
    (hb _ hp.2.2 _ hp.1) (norm_nonneg _) (mul_nonneg (le_max_right _ _) hA)

lemma lift_product (N : ℕ) (F G : ℍ → ℂ) (r s : Residues N) (τ : ℍ) :
    (weight τ:ℂ)*TernaryThetaLift.lift N F r τ*star (TernaryThetaLift.lift N G s τ) =
      (coveringDegree N:ℂ)⁻¹^2 *
        ∫ p, triple N F G r s (τ,p) ∂((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  unfold TernaryThetaLift.lift TernaryThetaDomainPairing.integral triple
  rw [show (fun p : ℍ×ℍ => (weight τ:ℂ)*pairing N F r p.1 τ*star (pairing N G s p.2 τ)) =
      fun p => (weight τ:ℂ)*(pairing N F r p.1 τ*star (pairing N G s p.2 τ)) by funext p;ring]
  rw [integral_const_mul,integral_prod_mul (fun z => pairing N F r z τ) (fun w => star (pairing N G s w τ))]
  simp only [Complex.star_def,map_mul,map_inv₀,map_natCast]
  rw [integral_conj]
  ring

lemma source_factor (N : ℕ) (F G : ℍ → ℂ) (r s : Residues N) (K : Set ℍ) (p : ℍ×ℍ) :
    (∫ τ in K, triple N F G r s (τ,p)) = star (F p.1)*G p.2*gramKernel N r s K p.1 p.2 := by
  unfold triple pairing gramKernel
  simp only [star_mul,star_star]
  rw [show (fun τ => (weight τ:ℂ)*(star (F p.1)*normalized N r p.1 τ)*
      (star (normalized N s p.2 τ)*G p.2)) =
      fun τ => (star (F p.1)*G p.2)*((weight τ:ℂ)*normalized N r p.1 τ*star (normalized N s p.2 τ)) by funext τ;ring]
  exact integral_const_mul _ _

/-- Genuine compact-target adjoint identity, with two untruncated original source domains. -/
lemma bilinear (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F)
    (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    (r s : Residues N) {K : Set ℍ} (hK : IsCompact K) :
    (∫ τ in K, (weight τ:ℂ)*TernaryThetaLift.lift N F r τ*star (TernaryThetaLift.lift N G s τ)) =
      (coveringDegree N:ℂ)⁻¹^2 *
        ∫ p, star (F p.1)*G p.2*gramKernel N r s K p.1 p.2
          ∂((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  simp_rw [lift_product]
  have ht : Integrable (Function.uncurry (fun τ p => triple N F G r s (τ,p)))
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N)))) := by
    convert! integrable_triple N F G hF hG hdF hdG r s hK using 1
  rw [integral_const_mul,integral_integral_swap ht]
  simp_rw [source_factor]

lemma integrable_source_kernel (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F)
    (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    (r s : Residues N) {K : Set ℍ} (hK : IsCompact K) :
    Integrable (fun p : ℍ×ℍ => star (F p.1)*G p.2*gramKernel N r s K p.1 p.2)
      ((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  have h := (integrable_triple N F G hF hG hdF hdG r s hK).integral_prod_right
  simpa only [source_factor] using h

end DirichletWeylBound.TernaryThetaCompactAdjoint
