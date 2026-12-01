module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarThetaCompactAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarThetaPairedMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfWeightTargetMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScalarThetaFullAdjoint
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain ScalarThetaCompactAdjoint

lemma norm_triple_le (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (hω : ∀τ,0≤ω τ) (τ z w : ℍ) :
    ‖triple ω κ η F G (τ,z,w)‖≤
      (ω τ*‖pairing κ F z τ‖^2+ω τ*‖pairing η G w τ‖^2)/2 := by
  have h := mul_nonneg (hω τ) (sq_nonneg (‖pairing κ F z τ‖-‖pairing η G w τ‖))
  simp only [triple,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hω τ)]
  nlinarith

lemma fdo_height {τ : ℍ} (hτ : τ∈ModularGroup.fdo) : (1/2:ℝ)≤τ.im := by
  have h := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
  have hv := τ.im_pos
  nlinarith

/-- Whole-target Fubini from genuine uniformly bounded paired scalar masses on the original source. -/
lemma integrable_triple (N : ℕ) [NeZero N] (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (hω : Continuous ω) (hω0 : ∀τ,0≤ω τ) (hκ : Continuous (Function.uncurry κ))
    (hη : Continuous (Function.uncurry η)) (hF : Continuous F) (hG : Continuous G)
    (hbF : ∃ A : ℝ,0≤A ∧ ∀z∈domain N,∀τ : ℍ,(1/2:ℝ)≤τ.im → ω τ*‖pairing κ F z τ‖^2≤A)
    (hbG : ∃ B : ℝ,0≤B ∧ ∀z∈domain N,∀τ : ℍ,(1/2:ℝ)≤τ.im → ω τ*‖pairing η G z τ‖^2≤B) :
    Integrable (triple ω κ η F G)
      ((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N)))) := by
  let : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr HyperbolicQuotient.volume_fdo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (domain N)) := isFiniteMeasure_restrict.mpr (volume_lt_top N).ne
  obtain ⟨A,hA,ha⟩ := hbF
  obtain ⟨B,hB,hb⟩ := hbG
  apply (integrable_const ((A+B)/2)).mono' (continuous_triple ω κ η F G hω hκ hη hF hG).aestronglyMeasurable
  have hmem : ∀ᵐ p ∂((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain N)).prod
      (volume.restrict (domain N)))),p∈ModularGroup.fdo ×ˢ (domain N ×ˢ domain N) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (ModularGroup.isOpen_fdo.measurableSet.prod
      ((measurableSet_domain N).prod (measurableSet_domain N)))).mpr
    filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
    simp only [Set.mem_prod,hτ,true_and]
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((measurableSet_domain N).prod (measurableSet_domain N))).mpr
    filter_upwards [ae_restrict_mem (measurableSet_domain N)] with z hz
    filter_upwards [ae_restrict_mem (measurableSet_domain N)] with w hw
    exact ⟨hz,hw⟩
  filter_upwards [hmem] with p hp
  have hτ := fdo_height hp.1
  exact (norm_triple_le ω κ η F G hω0 p.1 p.2.1 p.2.2).trans
    (by linarith [ha p.2.1 hp.2.1 p.1 hτ,hb p.2.2 hp.2.2 p.1 hτ])

lemma integrable_lift_product (N : ℕ) (ω : ℍ → ℝ) (κ η : ℍ → ℍ → ℂ) (F G : ℍ → ℂ)
    (ht : Integrable (triple ω κ η F G)
      ((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N))))) :
    IntegrableOn (fun τ=>(ω τ:ℂ)*lift N κ F τ*star (lift N η G τ)) ModularGroup.fdo := by
  have h := ht.integral_prod_left
  have hh := h.const_mul ((coveringDegree N:ℂ)⁻¹^2)
  exact hh.congr (ae_of_all _ (fun τ=>(lift_product N ω κ η F G τ).symm))

lemma integrable_lift_norm_sq (N : ℕ) (ω : ℍ → ℝ) (κ : ℍ → ℍ → ℂ) (F : ℍ → ℂ)
    (hω : ∀τ,0≤ω τ)
    (ht : Integrable (triple ω κ κ F F)
      ((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N))))) :
    IntegrableOn (fun τ=>ω τ*‖lift N κ F τ‖^2) ModularGroup.fdo := by
  have h := (integrable_lift_product N ω κ κ F F ht).norm
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hω _)] at h
  unfold IntegrableOn
  convert h using 1
  ext τ
  ring

lemma norm_sq_eq (N : ℕ) (ω : ℍ → ℝ) (κ : ℍ → ℍ → ℂ) (F : ℍ → ℂ)
    (ht : Integrable (triple ω κ κ F F)
      ((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain N)).prod (volume.restrict (domain N))))) :
    (((∫τ in ModularGroup.fdo,ω τ*‖lift N κ F τ‖^2):ℝ):ℂ)=
      (coveringDegree N:ℂ)⁻¹^2 * ∫p,star (F p.1)*F p.2*gramKernel ω κ κ ModularGroup.fdo p.1 p.2
        ∂((volume.restrict (domain N)).prod (volume.restrict (domain N))) := by
  rw [←integral_complex_ofReal]
  convert bilinear N ω κ κ F F ht using 1
  congr 1
  funext τ
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.star_def,mul_assoc,Complex.mul_conj']

end DirichletWeylBound.ScalarThetaFullAdjoint
