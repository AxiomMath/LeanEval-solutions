module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLRangeSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCosineReconstruction
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLaplacePackets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLLaplaceRange
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry KLLaplacePackets

/-- A spectral envelope whose exact weighted density is a decaying exponential. -/
def envelope (t : ℝ) : ℝ := Real.exp (-(Real.pi/4)*t)/(t*Real.sinh (Real.pi*t))

def spatialEnvelope (x : Positive) : ℝ := BesselKOrderDecay.zeroOrder ((x:ℝ)*Real.cos (Real.pi/4))

lemma continuous_spatialEnvelope : Continuous spatialEnvelope := by
  have hcos : 0<Real.cos (Real.pi/4) := BesselKOrderDecay.cos_pos (by positivity) (by linarith [Real.pi_pos])
  have hc : Continuous (fun x : Positive => BesselK.K 0 ((x:ℝ)*Real.cos (Real.pi/4))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (g:=BesselK.K 0) (f:=fun y : Positive => (y:ℝ)*Real.cos (Real.pi/4))
      (BesselK.hasDerivAt_K_x 0 (mul_pos x.property hcos)).continuousAt (by fun_prop)
  have he : spatialEnvelope=(fun x : Positive => (BesselK.K 0 ((x:ℝ)*Real.cos (Real.pi/4))).re) := by
    funext x
    rw [BesselKOrderDecay.K_zero_eq,Complex.ofReal_re]
    rfl
  rw [he]
  exact Complex.continuous_re.comp hc

lemma integrable_envelope : Integrable (fun t : Positive => envelope t) spectral := by
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le) envelope]
  have hi := (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi/4)<0) 0).const_mul (2/Real.pi^2)
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
  intro t ht
  have hs : Real.sinh (Real.pi*t)≠0 := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne'
  dsimp only
  simp only [smul_eq_mul,envelope,spectralWeight]
  field_simp [hs,(show 0<t from ht).ne']

lemma norm_packet_le (a : ℝ) {t : ℝ} (ht : 0<t) : ‖packet a t‖≤2*Real.pi/(t*Real.sinh (Real.pi*t)) := by
  have hs : 0<Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hc : |Real.cos (a*t)-1|≤2 := by
    have h := abs_sub (Real.cos (a*t)) 1
    have hc := Real.abs_cos_le_one (a*t)
    norm_num at h
    linarith
  rw [packet,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (mul_pos ht hs)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le) (mul_pos ht hs).le).trans_eq
  ring

lemma norm_kernel_le (a : ℝ) (t x : Positive) :
    ‖packet a t*BesselK.K (I*(t:ℝ)) x‖≤(2*Real.pi*envelope t)*spatialEnvelope x := by
  have hp := norm_packet_le a t.property
  have hk := BesselKOrderDecay.norm_K_le_shift_of_nonneg t.property.le x.property
    (show (0:ℝ)≤Real.pi/4 by positivity) (by linarith [Real.pi_pos])
  rw [norm_mul]
  have hs : 0<Real.sinh (Real.pi*(t:ℝ)) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property)
  apply (mul_le_mul hp hk (norm_nonneg _) (div_nonneg (by positivity) (mul_pos t.property hs).le)).trans_eq
  unfold envelope spatialEnvelope
  ring

/-- Absolute Fubini for every compact spatial test; the spectral packet need not be L1. -/
lemma integrable_pair (a : ℝ) (g : core) :
    Integrable (fun p : Positive×Positive => starRingEnd ℂ (g.val p.2)*
      (packet a p.1*BesselK.K (I*(p.1:ℝ)) p.2)) (spectral.prod spatial) := by
  have hs : Integrable (fun x : Positive => ‖g.val x‖*spatialEnvelope x) spatial :=
    ((continuous g).norm.mul continuous_spatialEnvelope).integrable_of_hasCompactSupport (compact g).norm.mul_right
  have hk : Measurable (fun p : Positive×Positive => BesselK.K (I*(p.1:ℝ)) p.2) :=
    KLSpatialKernel.measurable_K.comp (f:=fun p : Positive×Positive => ((p.1:ℝ),(p.2:ℝ))) (by fun_prop)
  apply ((integrable_envelope.const_mul (2*Real.pi)).mul_prod hs).mono'
    (((continuous_conj.measurable.comp ((continuous g).measurable.comp measurable_snd)).mul
      (((continuous_packet a).measurable.comp measurable_fst).mul hk)).aestronglyMeasurable)
  filter_upwards [] with p
  change ‖starRingEnd ℂ (g.val p.2)*(packet a p.1*BesselK.K (I*(p.1:ℝ)) p.2)‖≤
    (2*Real.pi*envelope p.1)*(‖g.val p.2‖*spatialEnvelope p.2)
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left (norm_kernel_le a p.1 p.2) (norm_nonneg _)).trans_eq (by ring)

/-- The literal synthesis of the explicit packet is a Laplace difference, including every constant. -/
theorem raw_eq (a : ℝ) (x : Positive) :
    KLIntegrableSynthesis.raw (fun t : Positive => packet a t) x=value a x := by
  rw [KLIntegrableSynthesis.raw,integral_spectral (fun t : ℝ => packet a t*BesselK.K (I*(t:ℝ)) x)]
  have he : (∫t : ℝ in Ioi 0,spectralWeight t • (packet a t*BesselK.K (I*(t:ℝ)) x))=
      (2/(Real.pi:ℂ))*(∫t : ℝ in Ioi 0,((Real.cos (a*t):ℂ)-1)*BesselK.K (I*(t:ℝ)) x) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Complex.real_smul,←mul_assoc,packet_weight a ht]
    push_cast
    ring
  rw [he]
  have hcos := (KLCosineReconstruction.integrable_cosine x.property a).integrableOn (s:=Ioi 0)
  have hk := (KLCosineReconstruction.integrable_order x.property).integrableOn (s:=Ioi 0)
  simp_rw [sub_mul,one_mul]
  rw [integral_sub hcos hk,mul_sub,KLCosineReconstruction.cosine_Ioi x.property a]
  have h0 := KLCosineReconstruction.cosine_Ioi x.property 0
  simp only [zero_mul,Real.cos_zero,Complex.ofReal_one,one_mul] at h0
  rw [h0]
  simp only [KLCosineReconstruction.laplace,value,Real.cosh_zero,mul_one,Complex.ofReal_sub]
  congr 1
  congr 1
  ring

/-- These genuine Laplace differences lie in the closed range of the original KL isometry. -/
theorem embedding_spectralVector (a : ℝ) : embedding (spectralVector a)=spatialVector a := by
  apply KLRangeSynthesis.embedding_eq (fun t : Positive => packet a t) (spectralVector a) (spectralVector_ae a)
    (spatialVector a) _ (integrable_pair a)
  filter_upwards [spatialVector_ae a] with x hx
  exact hx.trans (raw_eq a x).symm

end DirichletWeylBound.KLLaplaceRange
