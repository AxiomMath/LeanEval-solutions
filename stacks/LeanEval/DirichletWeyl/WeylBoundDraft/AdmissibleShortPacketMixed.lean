module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketJoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.AdmissibleShortPacketMixed
open AdmissibleShortPacketEnvelope ShortPacketJoint

/-- The actual corrected envelope before taking its spatial-scale or spectral derivatives. -/
def envelope {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ) : ℂ :=
  jet χ 0 0 0 s T Δ b y₁ y₂ v

lemma hasDerivAt_jet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (fun y₁ => jet χ j l m s T Δ b y₁ y₂ v)
      (jet χ j (l+1) m s T Δ b y₁ y₂ v) y₁ := by
  have h := (AdmissibleShortPacketJoint.hasFDerivAt_jet χ j l m hs hΔ hDT hb
    (p := (y₁,y₂,v)) ⟨hy₁,hy₂⟩).comp_hasDerivAt y₁
    ((hasDerivAt_id y₁).prodMk ((hasDerivAt_const y₁ y₂).prodMk (hasDerivAt_const y₁ v)))
  simpa [Function.comp_def,derivativeMap,coord1,coord2,coord3,smul_eq_mul] using h

lemma hasDerivAt_jet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (fun y₂ => jet χ j l m s T Δ b y₁ y₂ v)
      (jet χ j l (m+1) s T Δ b y₁ y₂ v) y₂ := by
  have h := (AdmissibleShortPacketJoint.hasFDerivAt_jet χ j l m hs hΔ hDT hb
    (p := (y₁,y₂,v)) ⟨hy₁,hy₂⟩).comp_hasDerivAt y₂
    ((hasDerivAt_const y₂ y₁).prodMk ((hasDerivAt_id y₂).prodMk (hasDerivAt_const y₂ v)))
  simpa [Function.comp_def,derivativeMap,coord1,coord2,coord3,smul_eq_mul] using h

lemma iteratedDeriv_jet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv l (fun y₁ => jet χ j 0 m s T Δ b y₁ y₂ v) y₁=jet χ j l m s T Δ b y₁ y₂ v :=
  CoupledPlusInterior.iteratedDeriv_sequence (fun l y₁ => jet χ j l m s T Δ b y₁ y₂ v)
    (fun l _ hy₁ => hasDerivAt_jet_y1 χ j l m hs hΔ hDT hb hy₁ hy₂ v) l hy₁

lemma iteratedDeriv_jet_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => jet χ j 0 0 s T Δ b y₁ y₂ v) y₁) y₂=jet χ j l m s T Δ b y₁ y₂ v := by
  have he : (fun y₂ => iteratedDeriv l (fun y₁ => jet χ j 0 0 s T Δ b y₁ y₂ v) y₁)=ᶠ[𝓝 y₂]
      fun y₂ => jet χ j l 0 s T Δ b y₁ y₂ v := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_jet_y1 χ j l 0 hs hΔ hDT hb hy₁ hz v
  rw [he.iteratedDeriv_eq]
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun m y₂ => jet χ j l m s T Δ b y₁ y₂ v)
    (fun m _ hy₂ => hasDerivAt_jet_y2 χ j l m hs hΔ hDT hb hy₁ hy₂ v) m hy₂

/-- Actual mixed derivatives, with no replacement of the corrected spectral test. -/
lemma envelope_mixed_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v=jet χ j l m s T Δ b y₁ y₂ v := by
  unfold envelope
  simp_rw [iteratedDeriv_jet_mixed χ 0 l m hs hΔ hDT hb hy₁ hy₂]
  rw [AdmissibleShortPacketDerivatives.iteratedDeriv_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂]

/-- The true mixed derivatives have Delta^j scaling, independent of the center T. -/
theorem exists_mixed_bound (j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖(y₁:ℂ)^l*(y₂:ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖≤C*Δ^j := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂
  rw [envelope_mixed_deriv χ j l m hs hΔ hDT hbt hy₁ hy₂]
  exact hb χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂

/-- All actual mixed derivatives retain arbitrary Delta-scaled tails. -/
theorem exists_mixed_decay (N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →
      ‖(y₁:ℂ)^l*(y₂:ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖≤C*Δ^j/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortPacketDecay.exists_scaled_decay N j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂
  rw [envelope_mixed_deriv χ j l m hs hΔ (by nlinarith) hbt.le hy₁ hy₂]
  exact hb χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂

end DirichletWeylBound.AdmissibleShortPacketMixed
