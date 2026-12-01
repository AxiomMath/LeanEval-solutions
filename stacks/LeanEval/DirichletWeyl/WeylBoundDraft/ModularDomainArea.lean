module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularAreaIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModularDomainArea
open Complex MeasureTheory Set HyperbolicQuotient PoincareUnfolding ModularAreaIntegral

def region : Set (ℝ×ℝ) := {p | p.1∈Ioo (-1/2:ℝ) (1/2) ∧ Real.sqrt (1-p.1^2)<p.2}

def weight (p : ℝ×ℝ) : ℂ := (((1/p.2)^2:ℝ):ℂ)

lemma measurable_region : MeasurableSet region :=
  ((measurable_fst measurableSet_Ioo).inter (measurableSet_lt (by fun_prop) measurable_snd))

lemma coe_fdo : UpperHalfPlane.coe '' ModularGroup.fdo = Complex.measurableEquivRealProd ⁻¹' region := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.re∈Ioo (-1/2:ℝ) (1/2) ∧ Real.sqrt (1-z.re^2)<z.im
    have hx := abs_lt.mp hz.2
    have hpos := one_sub_sq_pos (show z.re∈Icc (-1/2:ℝ) (1/2) from ⟨by linarith [hx.1],hx.2.le⟩)
    refine ⟨⟨by linarith [hx.1],hx.2⟩,?_⟩
    have hs := Real.sq_sqrt hpos.le
    have hn := hz.1
    rw [Complex.normSq_apply] at hn
    change 1<z.re*z.re+z.im*z.im at hn
    have hnon := Real.sqrt_nonneg (1-z.re^2)
    nlinarith [z.im_pos]
  · rintro ⟨hx,hy⟩
    change w.re∈Ioo (-1/2:ℝ) (1/2) at hx
    change Real.sqrt (1-w.re^2)<w.im at hy
    have hpos := one_sub_sq_pos (show w.re∈Icc (-1/2:ℝ) (1/2) from ⟨hx.1.le,hx.2.le⟩)
    have hw : 0<w.im := (Real.sqrt_pos.mpr hpos).trans hy
    refine ⟨⟨w,hw⟩,⟨?_,?_⟩,rfl⟩
    swap
    · change |w.re|<1/2
      exact abs_lt.mpr ⟨by linarith [hx.1],hx.2⟩
    rw [Complex.normSq_apply]
    change 1<w.re*w.re+w.im*w.im
    have hs := Real.sq_sqrt hpos.le
    have hnon := Real.sqrt_nonneg (1-w.re^2)
    nlinarith

lemma lift_weight (p : ℝ×ℝ) : complexLift (fun _ => (1:ℂ)) (Complex.measurableEquivRealProd.symm p)=weight p := by
  simp [complexLift,weight,Complex.real_smul]

lemma integrable_weight : IntegrableOn weight region := by
  have hi := (hyperbolic_integrableOn_iff (fun _ => (1:ℂ)) ModularGroup.fdo
    ModularGroup.isOpen_fdo.measurableSet).mp (integrableOn_const volume_fdo_lt_top.ne)
  rw [coe_fdo] at hi
  have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (f:=complexLift (fun _ => (1:ℂ))) (s:=region)).mp
  exact (h (by simpa only [MeasurableEquiv.image_symm] using hi)).congr_fun
    (fun p _ => lift_weight p) measurable_region

/-- The actual modular-domain volume is the genuine two-dimensional coordinate integral. -/
lemma volume_coordinates : ((volume ModularGroup.fdo).toReal:ℂ)=∫ p in region,weight p := by
  have h := hyperbolic_setIntegral (fun _ => (1:ℂ)) ModularGroup.fdo ModularGroup.isOpen_fdo.measurableSet
  have he := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (complexLift (fun _ => (1:ℂ))) region
  rw [MeasurableEquiv.image_symm,←coe_fdo] at he
  simpa [integral_const,Measure.real,Complex.real_smul,complexLift,weight] using h.trans he

/-- Literal Fubini separates the variable lower circular boundary and the hyperbolic density. -/
lemma integral_coordinates : (∫ p in region,weight p)=
    ∫ x : ℝ in Ioo (-1/2:ℝ) (1/2), ∫ y : ℝ in Ioi (Real.sqrt (1-x^2)), (((1/y)^2:ℝ):ℂ) := by
  rw [←integral_indicator measurable_region,Measure.volume_eq_prod]
  have hi : Integrable (region.indicator weight) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using (integrable_indicator_iff measurable_region).mpr integrable_weight
  rw [integral_prod _ hi,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    by_cases hx : x∈Ioo (-1/2:ℝ) (1/2)
    · rw [Set.indicator_of_mem hx,←integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by simp_all [region,weight,Set.indicator])
    · rw [Set.indicator_of_notMem hx]
      have hn : ∀ y : ℝ, (x,y)∉region := fun y hy => hx hy.1
      have he : (fun y : ℝ => region.indicator weight (x,y))=fun _ => 0 :=
        funext (fun y => Set.indicator_of_notMem (hn y) weight)
      dsimp only
      rw [he,integral_zero])

/-- Exact hyperbolic area of the original standard open modular fundamental domain. -/
theorem volume_fdo : (volume ModularGroup.fdo).toReal=Real.pi/3 := by
  have h : ((volume ModularGroup.fdo).toReal:ℂ)=(Real.pi/3:ℝ) := by
    rw [volume_coordinates,integral_coordinates]
    calc
      _ = ∫ x : ℝ in Ioo (-1/2:ℝ) (1/2), ((1/Real.sqrt (1-x^2):ℝ):ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        rw [integral_complex_ofReal,integral_inverse_square (Real.sqrt_pos.mpr
          (one_sub_sq_pos ⟨hx.1.le,hx.2.le⟩))]
      _ = _ := by rw [integral_complex_ofReal,area_integral]
  exact Complex.ofReal_injective h

end DirichletWeylBound.ModularDomainArea
