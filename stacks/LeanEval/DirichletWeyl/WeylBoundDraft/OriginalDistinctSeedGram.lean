module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedSeedDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMixedGramLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicSeedDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalDistinctSeedGram
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open OriginalGramModulusLimit OriginalNoncompactPoincare
open scoped Topology ComplexConjugate

/-- The full original mixed-seed Gram, with its mixed diagonal and ordered modulus terms. -/
def gram {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (n m:ℕ) (φ ψ:ℝ→ℂ) : ℂ :=
  (if n=m then ∫y:ℝ in Ioi 0,MixedSeedDiagonal.kernel φ ψ y else 0)+
    ∑'r:ℕ+,term χ n m φ ψ r

variable (F G:ℝ→ℂ) (hF:Continuous F) (hG:Continuous G)
    (hFm:Integrable (momentDensity F)) (hGm:Integrable (momentDensity G))
    {CF CG:ℝ} (hCF:0≤CF) (hCG:0≤CG)
    (hFb:∀r,‖F r‖≤CF*Real.exp r) (hGb:∀r,‖G r‖≤CG*Real.exp r)
    (heF:IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (heG:IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed G y‖^2/y^2) (Ioi 0))
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

include hFm hCG hGb in
/-- Absolute convergence of the original ordered modulus series for two different seeds. -/
theorem summable_norm (n m:ℕ) (hn:0<n) (hm:0<m) :
    Summable (fun r:ℕ+ => ‖term χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) r‖) :=
  OriginalGramModulusLimit.summable_norm F G hFm hCG hGb n m hn hm χ

include hF hG hFm hCG hGb heF heG in
/-- Two independent compact approximations converge to the literal mixed-seed full Gram. -/
theorem tendsto_gram (n m:ℕ) (hn:0<n) (hm:0<m) :
    Tendsto (fun p:ℕ×ℕ => PoincareGram.gram χ (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation p.1 (LogSchwartzSeed.seed F)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation p.2 (LogSchwartzSeed.seed G)))) atTop
      (𝓝 (gram χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hc (j k:ℕ) := PoincareBesselScaling.continuous j _
    (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hF))
  have hd (j k:ℕ) := PoincareBesselScaling.continuous j _
    (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hG))
  simp_rw [OriginalMixedGramLimit.gram_eq_tsum χ n m _ _ (hc n _) (hd m _)
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos _)) hnR)
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos _)) hmR)
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support _ _))
    (PoincareBesselScaling.support m hm _ (PositiveSeedApproximation.support _ _))]
  apply Tendsto.add _ (OriginalMixedGramLimit.tendsto_tsum F G hF.measurable hG.measurable
    hFm hCG hGb n m hn hm χ)
  by_cases hnm:n=m
  · subst m
    simp only [ite_true,PoincareGram.diagonalKernel,PoincareBesselScaling.seed,
      HyperbolicSeedDiagonal.integral_scale hnR]
    exact MixedSeedDiagonal.tendsto_integral (MixedSeedDiagonal.integrable
      (LogSchwartzSeed.continuousOn hF) (LogSchwartzSeed.continuousOn hG) heF heG)
  · simpa only [hnm,ite_false] using (tendsto_const_nhds :
      Tendsto (fun _:ℕ×ℕ => (0:ℂ)) atTop (𝓝 0))

include hF hG hFm hGm hCF hCG hFb hGb heF heG in
/-- Genuine inner product of two distinct original noncompact Poincare vectors. -/
theorem inner_eq (n m:ℕ) (hn:0<n) (hm:0<m) :
    inner ℂ (vector χ m hm (LogSchwartzSeed.seed G) (LogSchwartzSeed.continuousOn hG))
      (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))=
      gram χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) := by
  have ht := ((tendsto_vector G hG hGm hCG hGb heG χ m hm).comp
    MixedKernelCutoffLimit.tendsto_snd_atTop).inner (𝕜:=ℂ)
      ((tendsto_vector F hF hFm hCF hFb heF χ n hn).comp MixedKernelCutoffLimit.tendsto_fst_atTop)
  have hg := tendsto_gram F G hF hG hFm hCG hGb heF heG χ n m hn hm
  have hg' : Tendsto (fun p:ℕ×ℕ => inner ℂ
      (compactVector χ m hm (LogSchwartzSeed.seed G) (LogSchwartzSeed.continuousOn hG) p.2)
      (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) p.1)) atTop
      (𝓝 (gram χ n m (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G))) := by
    simpa only [compactVector,←PoincareDomainL2.gram_eq_inner] using hg
  exact tendsto_nhds_unique ht hg'

end DirichletWeylBound.OriginalDistinctSeedGram
