module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScalarThetaCompactAdjoint
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain

/-- Scalar theta pairing on the original principal source domain. -/
def pairing (κ : ℍ → ℍ → ℂ) (F : ℍ → ℂ) (z τ : ℍ) : ℂ := star (F z)*κ z τ

def lift (N : ℕ) (κ : ℍ → ℍ → ℂ) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (coveringDegree N:ℂ)⁻¹ * ∫ z in domain N, pairing κ F z τ

def gramKernel (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (K : Set ℍ) (z w : ℍ) : ℂ :=
  ∫ τ in K, (ω τ:ℂ)*κ z τ*star (η w τ)

def triple (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (p : ℍ × (ℍ × ℍ)) : ℂ :=
  (ω p.1:ℂ)*pairing κ F p.2.1 p.1*star (pairing η G p.2.2 p.1)

lemma continuous_triple (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (hω : Continuous ω) (hκ : Continuous (Function.uncurry κ))
    (hη : Continuous (Function.uncurry η)) (hF : Continuous F) (hG : Continuous G) :
    Continuous (triple ω κ η F G) := by
  have hk : Continuous (fun p : ℍ×ℍ => pairing κ F p.1 p.2) :=
    (hF.comp continuous_fst).star.mul hκ
  have he : Continuous (fun p : ℍ×ℍ => pairing η G p.1 p.2) :=
    (hG.comp continuous_fst).star.mul hη
  exact ((Complex.continuous_ofReal.comp (hω.comp continuous_fst)).mul
    (hk.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).mul
    (he.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).star

/-- Compact-target integrability from actual uniform bounds on both full source domains. -/
lemma integrable_triple (N : ℕ) [NeZero N] (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (hω : Continuous ω) (hκ : Continuous (Function.uncurry κ))
    (hη : Continuous (Function.uncurry η)) (hF : Continuous F) (hG : Continuous G)
    {K : Set ℍ} (hK : IsCompact K)
    (hbF : ∃ A : ℝ, 0≤A ∧ ∀z∈domain N,∀τ∈K,‖pairing κ F z τ‖≤A)
    (hbG : ∃ B : ℝ, 0≤B ∧ ∀z∈domain N,∀τ∈K,‖pairing η G z τ‖≤B) :
    Integrable (triple ω κ η F G)
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N)))) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (domain N)) := isFiniteMeasure_restrict.mpr (volume_lt_top N).ne
  obtain ⟨A,hA,ha⟩ := hbF
  obtain ⟨B,hB,hb⟩ := hbG
  obtain ⟨C,hc⟩ := (hK.image hω.norm).bddAbove
  apply (integrable_const (max C 0*A*B)).mono'
    (continuous_triple ω κ η F G hω hκ hη hF hG).aestronglyMeasurable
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
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real]
  exact mul_le_mul (mul_le_mul ((hc ⟨p.1,hp.1,rfl⟩).trans (le_max_left _ _))
    (ha _ hp.2.1 _ hp.1) (norm_nonneg _) (le_max_right _ _))
    (hb _ hp.2.2 _ hp.1) (norm_nonneg _) (mul_nonneg (le_max_right _ _) hA)

lemma lift_product (N : ℕ) (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ) (τ : ℍ) :
    (ω τ:ℂ)*lift N κ F τ*star (lift N η G τ) =
      (coveringDegree N:ℂ)⁻¹^2 *
        ∫ p, triple ω κ η F G (τ,p) ∂((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  unfold lift triple
  rw [show (fun p : ℍ×ℍ => (ω τ:ℂ)*pairing κ F p.1 τ*star (pairing η G p.2 τ)) =
      fun p => (ω τ:ℂ)*(pairing κ F p.1 τ*star (pairing η G p.2 τ)) by funext p;ring]
  rw [integral_const_mul,integral_prod_mul (fun z => pairing κ F z τ) (fun w => star (pairing η G w τ))]
  simp only [Complex.star_def,map_mul,map_inv₀,map_natCast]
  rw [integral_conj]
  ring

lemma source_factor (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ) (K : Set ℍ) (p : ℍ×ℍ) :
    (∫ τ in K, triple ω κ η F G (τ,p)) = star (F p.1)*G p.2*gramKernel ω κ η K p.1 p.2 := by
  unfold triple pairing gramKernel
  simp only [star_mul,star_star]
  rw [show (fun τ => (ω τ:ℂ)*(star (F p.1)*κ p.1 τ)*(star (η p.2 τ)*G p.2)) =
      fun τ => (star (F p.1)*G p.2)*((ω τ:ℂ)*κ p.1 τ*star (η p.2 τ)) by funext τ;ring]
  exact integral_const_mul _ _

/-- Exact Fubini identity retaining the reciprocal square of the original covering degree. -/
lemma bilinear (N : ℕ) (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    {K : Set ℍ}
    (ht : Integrable (triple ω κ η F G)
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N))))) :
    (∫ τ in K, (ω τ:ℂ)*lift N κ F τ*star (lift N η G τ)) =
      (coveringDegree N:ℂ)⁻¹^2 * ∫ p, star (F p.1)*G p.2*gramKernel ω κ η K p.1 p.2
        ∂((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  simp_rw [lift_product]
  have hu : Integrable (Function.uncurry (fun τ p => triple ω κ η F G (τ,p)))
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N)))) := ht
  rw [integral_const_mul,integral_integral_swap hu]
  simp_rw [source_factor]

lemma integrable_source_kernel (N : ℕ) (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    {K : Set ℍ}
    (ht : Integrable (triple ω κ η F G)
      ((volume.restrict K).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N))))) :
    Integrable (fun p : ℍ×ℍ => star (F p.1)*G p.2*gramKernel ω κ η K p.1 p.2)
      ((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  simpa only [source_factor] using ht.integral_prod_right

end DirichletWeylBound.ScalarThetaCompactAdjoint
