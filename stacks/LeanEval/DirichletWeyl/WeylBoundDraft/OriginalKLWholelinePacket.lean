module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLHilbertConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSynthesisSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedKernelLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLWholelinePacket
open Complex Set MeasureTheory Filter
open scoped SchwartzMap Topology

def scaledProfile (c : ℝ) (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) : 𝓢(ℝ,ℂ) :=
  (KLWholelineFourier.profile h W hW).compSubConstCLM ℂ (-Real.log c)

lemma scaledProfile_log (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {c y : ℝ} (hc : 0<c) (hy : 0<y) :
    scaledProfile c h W hW (Real.log y)=KLCompactIsometry.synthesis h (c*y) := by
  rw [scaledProfile,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,
    KLWholelineFourier.profile_apply h he W hW,Real.exp_add,Real.exp_log hy,Real.exp_log hc,mul_comm y c]

/-- Whole-function identification of the actual noncompact original synthesized seed. -/
theorem seed_eq (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {c : ℝ} (hc : 0<c) :
    PoincareKLSeed.seed c (KLCompactIsometry.synthesis h)=LogSchwartzSeed.seed (scaledProfile c h W hW) := by
  funext y
  by_cases hy : 0<y
  · exact congrArg (fun z : ℂ => (Real.sqrt y:ℂ)*z) (scaledProfile_log h he W hW hc hy).symm
  · simp [PoincareKLSeed.seed,LogSchwartzSeed.seed,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hy)]

theorem original_seed_eq (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    OriginalKLSynthesisSeed.seed h=LogSchwartzSeed.seed (scaledProfile (2*Real.pi) h W hW) :=
  seed_eq h he W hW (by positivity)

/-- All-real inversion in the original KL forward transform, including the central order zero. -/
theorem forward_synthesis (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) (t : ℝ) :
    PoincareKLSeed.forward (KLCompactIsometry.synthesis h) t=h |t| := by
  rw [OriginalKLHilbertConsumer.forward_eq]
  exact KLWholelineInversion.inversion_abs h hh he W hW t

/-- The actual original index-one vertical transform recovers the noncompact even packet. -/
theorem transform_synthesis (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) (t : ℝ) :
    OriginalPoincareBessel.transform (I*t) 1 (OriginalKLSynthesisSeed.seed h)=h |t| := by
  rw [OriginalKLSynthesisSeed.transform_eq]
  exact forward_synthesis h hh he W hW t

/-- Exact original vertical energy of the actual noncompact seed. -/
theorem isometry (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    IntegrableOn (fun y : ℝ => ‖OriginalKLSynthesisSeed.seed h y‖^2/y^2) (Ioi 0) ∧
    (∫y:ℝ in Ioi 0,‖OriginalKLSynthesisSeed.seed h y‖^2/y^2)=
      (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t)) := by
  obtain ⟨hi,he⟩ := KLWholelineInversion.isometry h hh W hW
  have hp : (0:ℝ)<2*Real.pi := by positivity
  exact ⟨PoincareKLSeed.integrable_energy hp _ hi,(PoincareKLSeed.energy_eq hp _).trans he⟩

/-- The actual noncompact packet also satisfies the previously proved fixed finite-modulus limit. -/
theorem tendsto_offDiagonal (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ))
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i∈s,0<n i)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {l : ℝ} (hl : 0<l) :
    Tendsto (fun k : ℕ => CommonBesselGeometry.offDiagonal s a n
      (PositiveSeedApproximation.approximation k (OriginalKLSynthesisSeed.seed h)) χ hl)
      atTop (𝓝 (CommonBesselGeometry.offDiagonal s a n (OriginalKLSynthesisSeed.seed h) χ hl)) := by
  rw [original_seed_eq h he W hW]
  exact CommonSeedKernelLimit.tendsto_offDiagonal _ s a n hn χ hl

end DirichletWeylBound.OriginalKLWholelinePacket
