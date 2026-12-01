module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalDistinctSeedGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOppositeModulusLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenPoincareGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalDistinctSeedOpposite
open MeasureTheory Set Filter UniversalKernelCubicBound OriginalNoncompactPoincare
open scoped Topology ComplexConjugate

/-- Literal signed original compact Gram with independently selected seeds and cutoffs. -/
def compact {q:ℕ} (χ:DirichletCharacter ℂ q) (n m:ℕ) (φ ψ:ℝ→ℂ) (p:ℕ×ℕ) : ℂ :=
  PoincareGram.gram χ (n:ℤ) (-(m:ℤ))
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation p.1 φ))
    (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation p.2 ψ))

lemma compact_inner {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (n m:ℕ) (hn:0<n) (hm:0<m) (φ ψ:ℝ→ℂ)
    (hφ:ContinuousOn φ (Ioi 0)) (hψ:ContinuousOn ψ (Ioi 0)) (p:ℕ×ℕ) :
    compact χ n m φ ψ p=inner ℂ (compactVector χ m hm ψ hψ p.2)
      (OriginalReflection.operator χ (compactVector χ n hn φ hφ p.1)) := by
  unfold compact compactVector
  rw [OriginalEvenPoincareGram.cross_inner]

variable (F G:ℝ→ℂ) (hF:Continuous F) (hG:Continuous G)
    (hFm:Integrable (momentDensity F)) (hGm:Integrable (momentDensity G))
    {CF CG:ℝ} (hCF:0≤CF) (hCG:0≤CG)
    (hFb:∀r,‖F r‖≤CF*Real.exp r) (hGb:∀r,‖G r‖≤CG*Real.exp r)
    (heF:IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (heG:IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed G y‖^2/y^2) (Ioi 0))
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

include hF hG hFm hCG hGb in
/-- The full opposite-sign modulus series is the genuine two-cutoff mixed limit. -/
theorem tendsto_gram (n m:ℕ) (hn:0<n) (hm:0<m) :
    Tendsto (compact χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G)) atTop
      (𝓝 (∑'r:ℕ+,OriginalOppositeModulusLimit.term χ n m
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r)) := by
  have he (p:ℕ×ℕ) : compact χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) p=
      ∑'r:ℕ+,OriginalOppositeModulusLimit.term χ n m
        (PositiveSeedApproximation.approximation p.1 (LogSchwartzSeed.seed F))
        (PositiveSeedApproximation.approximation p.2 (LogSchwartzSeed.seed G)) r := by
    exact OriginalOppositeModulusLimit.gram_eq_tsum χ n m hn hm _ _
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous p.1 (LogSchwartzSeed.continuousOn hF)))
      (PoincareBesselScaling.continuous m _ (PositiveSeedApproximation.continuous p.2 (LogSchwartzSeed.continuousOn hG)))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos p.1)) (by exact_mod_cast hn))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos p.2)) (by exact_mod_cast hm))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support p.1 _))
      (PoincareBesselScaling.support m hm _ (PositiveSeedApproximation.support p.2 _))
  exact (OriginalOppositeModulusLimit.tendsto_tsum F G hF.measurable hG.measurable hFm hCG hGb n m hn hm χ).congr'
    (Eventually.of_forall (fun p => (he p).symm))

include hF hG hFm hGm hCF hCG hFb hGb heF heG in
/-- The actual reflected two-seed Hilbert pairing equals the full opposite modulus sum. -/
theorem inner_eq (n m:ℕ) (hn:0<n) (hm:0<m) :
    inner ℂ (vector χ m hm (LogSchwartzSeed.seed G) (LogSchwartzSeed.continuousOn hG))
      (OriginalReflection.operator χ (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))=
      ∑'r:ℕ+,OriginalOppositeModulusLimit.term χ n m
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r := by
  have ht := ((tendsto_vector G hG hGm hCG hGb heG χ m hm).comp
    MixedKernelCutoffLimit.tendsto_snd_atTop).inner (𝕜:=ℂ)
      ((tendsto_map F hF hFm hCF hFb heF χ (OriginalReflection.operator χ) n hn).comp
        MixedKernelCutoffLimit.tendsto_fst_atTop)
  have hi : Tendsto (compact χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G)) atTop
      (𝓝 (inner ℂ (vector χ m hm (LogSchwartzSeed.seed G) (LogSchwartzSeed.continuousOn hG))
        (OriginalReflection.operator χ (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))))) := by
    simpa only [Function.comp_def,←compact_inner χ n m hn hm] using ht
  exact tendsto_nhds_unique hi (tendsto_gram F G hF hG hFm hCG hGb χ n m hn hm)

end DirichletWeylBound.OriginalDistinctSeedOpposite
