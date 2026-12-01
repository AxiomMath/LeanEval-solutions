module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHyperbolicCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSplitCoordinates
open Complex UpperHalfPlane MeasureTheory Set PoincareUnfolding

/-- Literal slanted ray x=s*y through the origin, with total extension only outside y>0. -/
def ray (s y : ℝ) : ℍ := UpperHalfPlane.ofComplex (⟨s*y,y⟩:ℂ)

/-- The exact hyperbolic density after x=s*y: ds*dy/y. -/
def integrand (f : ℍ→ℂ) (p : ℝ×ℝ) : ℂ := (p.2:ℂ)⁻¹*f (ray p.1 p.2)

lemma measurable_integrand {f : ℍ→ℂ} (hf : Measurable f) : Measurable (integrand f) := by
  unfold integrand ray
  exact (Complex.measurable_ofReal.comp measurable_snd).inv.mul
    (hf.comp (CuspCoordinateMeasure.measurable_ofComplex.comp
      (Complex.measurableEquivRealProd.symm.measurable.comp
        ((measurable_fst.mul measurable_snd).prodMk measurable_snd))))

lemma integrand_cartesian (f : ℍ→ℂ) (s y : ℝ) :
    integrand f (s,y)=(y:ℂ)*complexLift f (⟨y*s,y⟩:ℂ) := by
  unfold integrand complexLift ray
  simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one]
  rw [mul_comm y s]
  by_cases hy : y=0
  · simp [hy]
  · have hy' : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy
    field_simp

lemma slice_integral (f : ℍ→ℂ) {y : ℝ} (hy : 0<y) :
    (∫ s : ℝ,integrand f (s,y))=∫ x : ℝ,complexLift f (⟨x,y⟩:ℂ) := by
  simp_rw [integrand_cartesian]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ=>complexLift f (⟨x,y⟩:ℂ)) y]
  rw [abs_of_pos (inv_pos.mpr hy),Complex.real_smul,Complex.ofReal_inv]
  have hy' : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp

lemma slice_norm_integral (f : ℍ→ℂ) {y : ℝ} (hy : 0<y) :
    (∫ s : ℝ,‖integrand f (s,y)‖)=∫ x : ℝ,‖complexLift f (⟨x,y⟩:ℂ)‖ := by
  simp_rw [integrand_cartesian,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ=>‖complexLift f (⟨x,y⟩:ℂ)‖) y,abs_of_pos (inv_pos.mpr hy),smul_eq_mul]
  field_simp

/-- Full joint absolute integrability in genuine split-ray coordinates, before changing integral order. -/
lemma integrable {f : ℍ→ℂ} (hf : Measurable f) (hi : Integrable f) :
    Integrable (integrand f) (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hc := OriginalHyperbolicCoordinates.integrable_coordinates f hi
  apply (integrable_prod_iff' (measurable_integrand hf).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hc.prod_left_ae,ae_restrict_mem measurableSet_Ioi] with y hy hyp
    have hs := ((MeasureTheory.integrable_comp_mul_left_iff
      (fun x : ℝ=>complexLift f (⟨x,y⟩:ℂ)) hyp.ne').mpr hy).const_mul (y:ℂ)
    simpa only [←integrand_cartesian] using hs
  · apply hc.integral_norm_prod_right.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (slice_norm_integral f hy).symm

/-- Genuine Fubini yields the complete upper-half-plane integral as the split-ray period integral. -/
lemma integral {f : ℍ→ℂ} (hf : Measurable f) (hi : Integrable f) :
    (∫ z : ℍ,f z)=∫ s : ℝ,∫ y in Ioi (0:ℝ),(y:ℂ)⁻¹*f (ray s y) := by
  rw [OriginalHyperbolicCoordinates.integral_coordinates f hi]
  have he : (∫ y in Ioi (0:ℝ),∫ x : ℝ,complexLift f (⟨x,y⟩:ℂ))=
      ∫ y in Ioi (0:ℝ),∫ s : ℝ,integrand f (s,y) := by
    exact setIntegral_congr_fun measurableSet_Ioi (fun y hy=>(slice_integral f hy).symm)
  rw [he]
  exact (integral_integral_swap (f:=fun s y=>integrand f (s,y)) (integrable hf hi)).symm

end DirichletWeylBound.OriginalSplitCoordinates
