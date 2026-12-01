module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketDerivatives

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.AdmissibleShortPacketDerivatives
open AdmissibleShortPacketEnvelope

lemma hasDerivAt_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    HasDerivAt (jet χ j l m s T Δ b y₁ y₂) (jet χ (j+1) l m s T Δ b y₁ y₂ v) v := by
  have h₀ := (ShortPacketDerivatives.hasDerivAt_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂ v).const_mul (((4*b^2+1:ℝ):ℂ))
  have h₁ := (ShortPacketDerivatives.hasDerivAt_jet_v χ (j+1) l m hs hΔ hDT hb hy₁ hy₂ v).const_mul (4*(b:ℂ)*(s:ℂ)*I)
  have h₂ := ShortPacketDerivatives.hasDerivAt_jet_v χ (j+2) l m hs hΔ hDT hb hy₁ hy₂ v
  have h := ((h₀.sub h₁).sub h₂).div_const (4*(T:ℂ)^2+1)
  have hf : jet χ j l m s T Δ b y₁ y₂ = fun w =>
      ((((4*b^2+1:ℝ):ℂ) * ShortPacketEnvelope.jet χ j l m s T Δ b y₁ y₂ w -
      4*(b:ℂ)*(s:ℂ)*I*ShortPacketEnvelope.jet χ (j+1) l m s T Δ b y₁ y₂ w) -
      ShortPacketEnvelope.jet χ (j+2) l m s T Δ b y₁ y₂ w)/(4*(T:ℂ)^2+1) :=
    funext fun w => jet_decomposition χ j l m hs hΔ hDT hb hy₁ hy₂ w
  rw [hf]
  refine h.congr_deriv ?_
  rw [jet_decomposition χ (j+1) l m hs hΔ hDT hb hy₁ hy₂ v]

lemma iteratedDeriv_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv j (jet χ 0 l m s T Δ b y₁ y₂) = jet χ j l m s T Δ b y₁ y₂ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂ v).deriv)

lemma iteratedDeriv_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv j (normalizedJet χ 0 l m s T Δ b y₁ y₂) = normalizedJet χ j l m s T Δ b y₁ y₂ := by
  funext v
  change iteratedDeriv j (fun w => (y₁:ℂ)^l*(y₂:ℂ)^m*jet χ 0 l m s T Δ b y₁ y₂ w) v = _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂]
  rfl

lemma smooth_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) : ContDiff ℝ ∞ (normalizedJet χ 0 l m s T Δ b y₁ y₂) := by
  have hjet : ContDiff ℝ ∞ (jet χ 0 l m s T Δ b y₁ y₂) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _ v
    rw [iteratedDeriv_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂]
    exact (hasDerivAt_jet_v χ j l m hs hΔ hDT hb hy₁ hy₂ v).differentiableAt
  exact contDiff_const.mul hjet

end DirichletWeylBound.AdmissibleShortPacketDerivatives
