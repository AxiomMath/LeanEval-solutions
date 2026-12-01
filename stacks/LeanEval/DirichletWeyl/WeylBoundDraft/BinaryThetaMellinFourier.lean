module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaMellinBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaFourierCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaMellinFourier
open Classical Complex UpperHalfPlane MeasureTheory Set
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaFourierCoefficients CuspFourierPhase
variable (q : ℕ) [NeZero q]

lemma continuous_point {y : ℝ} (hy : 0<y) : Continuous (point y hy) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ℝ=>(⟨x,y⟩:ℂ))
  have he : (fun x : ℝ=>(⟨x,y⟩:ℂ))=(fun x : ℝ=>(x:ℂ)+(y:ℂ)*Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact Complex.continuous_ofReal.add_const ((y:ℂ)*Complex.I)

/-- Absolute integrability of the actual horizontal Fourier/Mellin product. -/
lemma integrable_product (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) (n : ℤ) :
    Integrable (fun p : ℝ×ℝ=>phase (-n) p.1*((p.2:ℂ)^(s-1)*
      (normalized q A (point y hy p.1) p.2-zeroTerm q A)))
      ((volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hK := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).image (continuous_point hy)
  obtain ⟨g,hg,hbound⟩ := BinaryThetaMellinBounds.compact_majorant q A hK hs
  have hc : ContinuousOn (fun p : ℝ×ℝ=>phase (-n) p.1*((p.2:ℂ)^(s-1)*
      (normalized q A (point y hy p.1) p.2-zeroTerm q A))) (Ico (0:ℝ) 1×ˢIoi (0:ℝ)) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hn := BinaryThetaNormalizedBounds.continuousAt_joint q A (point y hy p.1) hp.2
    have hpnt : ContinuousAt (fun p : ℝ×ℝ=>(point y hy p.1,p.2)) p :=
      ((continuous_point hy).comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    have hpow : ContinuousAt (fun p : ℝ×ℝ=>(p.2:ℂ)^(s-1)) p :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt.cpow continuousAt_const
        (Or.inl (show 0<(p.2:ℂ).re from hp.2))
    exact ((CuspFourierPhase.smooth (-n)).continuous.comp continuous_fst).continuousAt.mul
      (hpow.mul ((ContinuousAt.comp (f:=fun p : ℝ×ℝ=>(point y hy p.1,p.2)) (x:=p) hn hpnt).sub continuousAt_const))
  have hm : AEStronglyMeasurable (fun p : ℝ×ℝ=>phase (-n) p.1*((p.2:ℂ)^(s-1)*
      (normalized q A (point y hy p.1) p.2-zeroTerm q A)))
      ((volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ioi)
  have h1 : Integrable (fun _ : ℝ=>(1:ℝ)) (volume.restrict (Ico (0:ℝ) 1)) := integrable_const 1
  apply (h1.mul_prod hg).mono' hm
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with p hp
  rw [norm_mul,CuspFourierPhase.norm_phase,one_mul,one_mul]
  exact hbound _ (mem_image_of_mem _ (Ico_subset_Icc_self hp.1)) _ hp.2

/-- Literal completed continuation equals its convergent theta integral. -/
lemma completed_integral (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinContinuation.completed q A z s=
      ∫t : ℝ in Ioi 0,(t:ℂ)^(s-1)*(normalized q A z t-zeroTerm q A) := by
  exact (BinaryEpsteinContinuation.hasMellin q A z hs).2.symm

/-- Genuine Fubini for the actual completed Epstein numerator. -/
lemma coefficient_completed (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>BinaryEpsteinContinuation.completed q A (point y hy x) s) n=
      ∫t : ℝ in Ioi 0,(t:ℂ)^(s-1)*UnitIntervalFourier.coeff
        (fun x=>normalized q A (point y hy x) t-zeroTerm q A) n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [completed_integral q A _ hs,←integral_const_mul]
  rw [integral_integral_swap (integrable_product q A hy hs n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  ring

end DirichletWeylBound.BinaryThetaMellinFourier
