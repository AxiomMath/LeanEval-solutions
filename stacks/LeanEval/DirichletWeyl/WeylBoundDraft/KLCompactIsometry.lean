module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPacketFubini
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPacketDampingRemoval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLCompactIsometry
open Complex Set Filter MeasureTheory KLSpectralPacketLimit
open scoped Topology

def synthesis (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2/Real.pi^2:ℂ)*∫t:ℝ in Ioi 0,h t*BesselK.K (I*t) x*(weight t:ℂ)

lemma synthesis_eq_packet {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hs : Function.support h⊆Icc a b) (x : ℝ) :
    synthesis h x=(2/Real.pi^2:ℂ)*KLPacketFubini.packet (weighted h) x := by
  unfold synthesis KLPacketFubini.packet
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)]
  · congr 1; funext t; unfold weighted; ring
  · have hz : h t=0 := by
      by_contra hz
      exact ht (ha.trans_le (hs hz).1)
    simp [hz]

lemma tendsto_damped_square {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    Tendsto (fun e => ∫x:ℝ in Ioi 0,x^(2*e-1)*‖KLPacketFubini.packet (weighted h) x‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((Real.pi^2/2)*(∫t:ℝ,‖h t‖^2*weight t))) := by
  have hlim := KLSpectralPacketLimit.tendsto_packet ha hh hc hs
  have heq : (fun e:ℝ => (((∫x:ℝ in Ioi 0,x^(2*e-1)*‖KLPacketFubini.packet (weighted h) x‖^2):ℝ):ℂ))
      =ᶠ[𝓝[>] (0:ℝ)] (fun e => (Real.pi/4:ℂ)*∫t:ℝ,weighted h t*
        KLSpectralKernel.slice e t (fun r => starRingEnd ℂ (weighted h r))) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact KLPacketFubini.integral_packet_coe he (continuous_weighted hh) (compact_weighted hc)
  have hcomplex := hlim.congr' heq.symm
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  simpa [Function.comp_def,←Complex.ofReal_pow] using hreal

lemma damping_eq (e : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0<x) :
    KLPacketDampingRemoval.damped e (fun x => ‖KLPacketFubini.packet f x‖^2/x) x=
      x^(2*e-1)*‖KLPacketFubini.packet f x‖^2 := by
  rw [KLPacketDampingRemoval.damped,Real.rpow_sub hx,Real.rpow_one]
  ring

/-- Actual compact K packets are square integrable in dx/x, with their exact spectral norm. -/
theorem packet_isometry {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    IntegrableOn (fun x:ℝ => ‖KLPacketFubini.packet (weighted h) x‖^2/x) (Ioi 0) ∧
      (∫x:ℝ in Ioi 0,‖KLPacketFubini.packet (weighted h) x‖^2/x)=
        (Real.pi^2/2)*(∫t:ℝ,‖h t‖^2*weight t) := by
  apply KLPacketDampingRemoval.integral_of_damped_limit
  · intro x hx
    exact div_nonneg (sq_nonneg _) hx.le
  · intro e he
    apply (KLPacketFubini.integrable_packet_real he (continuous_weighted hh) (compact_weighted hc)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (damping_eq e (weighted h) hx).symm
  · convert tendsto_damped_square ha hh hc hs using 1
    funext e
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => damping_eq e (weighted h) hx)

lemma norm_sq_synthesis {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hs : Function.support h⊆Icc a b) (x : ℝ) :
    ‖synthesis h x‖^2/x=(4/Real.pi^4)*(‖KLPacketFubini.packet (weighted h) x‖^2/x) := by
  rw [synthesis_eq_packet ha hs,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

/-- The genuine Kontorovich–Lebedev compact-packet isometry, with the conventional 2/pi² synthesis.
No surjectivity or completeness statement is included. -/
theorem isometry {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    IntegrableOn (fun x:ℝ => ‖synthesis h x‖^2/x) (Ioi 0) ∧
      (∫x:ℝ in Ioi 0,‖synthesis h x‖^2/x)=
        (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t)) := by
  obtain ⟨hi,heq⟩ := packet_isometry ha hh hc hs
  have hi' : IntegrableOn (fun x:ℝ => ‖synthesis h x‖^2/x) (Ioi 0) := by
    change Integrable (fun x:ℝ => ‖synthesis h x‖^2/x) (volume.restrict (Ioi 0))
    simpa only [norm_sq_synthesis ha hs] using hi.const_mul (4/Real.pi^4)
  refine ⟨hi',?_⟩
  simp_rw [norm_sq_synthesis ha hs]
  rw [integral_const_mul,heq]
  have hsupport : (∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t))=
      ∫t:ℝ,‖h t‖^2*weight t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)]
    · congr 1; funext t; unfold weight; ring
    · have hz : h t=0 := by
        by_contra hz
        exact ht (ha.trans_le (hs hz).1)
      simp [hz]
  rw [hsupport]
  field_simp
  ring

end DirichletWeylBound.KLCompactIsometry
