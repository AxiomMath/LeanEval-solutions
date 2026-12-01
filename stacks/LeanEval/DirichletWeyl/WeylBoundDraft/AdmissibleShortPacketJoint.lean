module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketJoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.AdmissibleShortPacketJoint
open AdmissibleShortPacketEnvelope ShortPacketJoint

/-- Joint smoothness of the literal corrected demodulated packet in both AFE scales and v. -/
theorem contDiffOn_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) :
    ContDiffOn ℝ ∞ (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2) region := by
  have h₀ := (contDiffOn_const (c := (((4*b^2+1:ℝ):ℂ)))).mul (ShortPacketJoint.contDiffOn_jet χ j l m hs hΔ hDT hb)
  have h₁ := (contDiffOn_const (c := (4*(b:ℂ)*(s:ℂ)*I))).mul (ShortPacketJoint.contDiffOn_jet χ (j+1) l m hs hΔ hDT hb)
  have h₂ := ShortPacketJoint.contDiffOn_jet χ (j+2) l m hs hΔ hDT hb
  apply (((h₀.sub h₁).sub h₂).mul (contDiffOn_const (c := (4*(T:ℂ)^2+1)⁻¹))).congr
  intro p hp
  simpa only [div_eq_mul_inv] using jet_decomposition χ j l m hs hΔ hDT hb hp.1 hp.2 p.2.2

/-- The true joint derivative is the three-component map of actual neighboring corrected jets. -/
theorem hasFDerivAt_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    {p : Domain} (hp : p∈region) :
    HasFDerivAt (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2)
      (derivativeMap (jet χ j (l+1) m s T Δ b p.1 p.2.1 p.2.2)
        (jet χ j l (m+1) s T Δ b p.1 p.2.1 p.2.2)
        (jet χ (j+1) l m s T Δ b p.1 p.2.1 p.2.2)) p := by
  have h₀ := (ShortPacketJoint.hasFDerivAt_jet χ j l m hs hΔ hDT hb hp).const_mul (((4*b^2+1:ℝ):ℂ))
  have h₁ := (ShortPacketJoint.hasFDerivAt_jet χ (j+1) l m hs hΔ hDT hb hp).const_mul (4*(b:ℂ)*(s:ℂ)*I)
  have h₂ := ShortPacketJoint.hasFDerivAt_jet χ (j+2) l m hs hΔ hDT hb hp
  have hh := ((h₀.sub h₁).sub h₂).const_mul (4*(T:ℂ)^2+1)⁻¹
  have he : (fun p : Domain => jet χ j l m s T Δ b p.1 p.2.1 p.2.2) =ᶠ[𝓝 p]
      fun p => (4*(T:ℂ)^2+1)⁻¹*(((4*b^2+1:ℝ):ℂ)*ShortPacketEnvelope.jet χ j l m s T Δ b p.1 p.2.1 p.2.2-
        4*(b:ℂ)*(s:ℂ)*I*ShortPacketEnvelope.jet χ (j+1) l m s T Δ b p.1 p.2.1 p.2.2-
        ShortPacketEnvelope.jet χ (j+2) l m s T Δ b p.1 p.2.1 p.2.2) := by
    filter_upwards [isOpen_region.mem_nhds hp] with z hz
    rw [jet_decomposition χ j l m hs hΔ hDT hb hz.1 hz.2 z.2.2]
    ring
  have h := hh.congr_of_eventuallyEq he
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp [derivativeMap,coord1,coord2,coord3,smul_eq_mul,
    jet_decomposition χ j (l+1) m hs hΔ hDT hb hp.1 hp.2 p.2.2,
    jet_decomposition χ j l (m+1) hs hΔ hDT hb hp.1 hp.2 p.2.2,
    jet_decomposition χ (j+1) l m hs hΔ hDT hb hp.1 hp.2 p.2.2]
  ring

end DirichletWeylBound.AdmissibleShortPacketJoint
