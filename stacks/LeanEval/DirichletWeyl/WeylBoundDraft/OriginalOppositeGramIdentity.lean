module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOppositeModulusLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactOppositeGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalOppositeGramIdentity
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalNoncompactPoincare OriginalNoncompactOppositeGram
open scoped Topology ComplexConjugate
variable (F : ℝ → ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0 ≤ CF)
  (hFb : ∀ r, ‖F r‖ ≤ CF * Real.exp r)
  (he : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hF

lemma compact_eq_tsum (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (p : ℕ × ℕ) :
    compactGram χ n m (LogSchwartzSeed.seed F) p =
      ∑' r : ℕ+, OriginalOppositeModulusLimit.term χ n m
        (PositiveSeedApproximation.approximation p.1 (LogSchwartzSeed.seed F))
        (PositiveSeedApproximation.approximation p.2 (LogSchwartzSeed.seed F)) r := by
  exact OriginalOppositeModulusLimit.gram_eq_tsum χ n m hn hm _ _
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous p.1 (LogSchwartzSeed.continuousOn hF)))
    (PoincareBesselScaling.continuous m _ (PositiveSeedApproximation.continuous p.2 (LogSchwartzSeed.continuousOn hF)))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos p.1)) (by exact_mod_cast hn))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos p.2)) (by exact_mod_cast hm))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support p.1 _))
    (PoincareBesselScaling.support m hm _ (PositiveSeedApproximation.support p.2 _))

include hFm hCF hFb in
/-- The actual raw opposite Gram has the absolutely convergent full-modulus limit. -/
theorem tendsto_full_gram (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Tendsto (compactGram χ n m (LogSchwartzSeed.seed F)) atTop
      (𝓝 (∑' r : ℕ+, OriginalOppositeModulusLimit.term χ n m
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed F) r)) := by
  exact (OriginalOppositeModulusLimit.tendsto_tsum F F hF.measurable hF.measurable hFm hCF hFb n m hn hm χ).congr'
    (Eventually.of_forall (fun p => (compact_eq_tsum F hF χ n m hn hm p).symm))

include hFm hCF hFb in
lemma gramLimit_eq_tsum (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    gramLimit χ n m (LogSchwartzSeed.seed F) =
      ∑' r : ℕ+, OriginalOppositeModulusLimit.term χ n m
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed F) r :=
  (tendsto_full_gram F hF hFm hCF hFb χ n m hn hm).limUnder_eq

include hFm hCF hFb he in
/-- The genuine reflection cross inner product equals the full original opposite Kloosterman sum. -/
theorem cross_inner (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (vector χ m hm (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))
      (negativeVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =
      ∑' r : ℕ+, OriginalOppositeModulusLimit.term χ n m
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed F) r := by
  rw [OriginalNoncompactOppositeGram.inner_eq F hF hFm hCF hFb he χ, gramLimit_eq_tsum F hF hFm hCF hFb χ n m hn hm]

include hFm hCF hFb in
lemma geometry_eq_tsum {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) (hn : ∀ i, 0 < n i) :
    geometry χ s a n (LogSchwartzSeed.seed F) =
      (∑ j ∈ s, ∑ i ∈ s, conj (a j)*a i*(∑' r : ℕ+, OriginalOppositeModulusLimit.term χ (n i) (n j)
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed F) r)).re := by
  unfold geometry
  simp_rw [gramLimit_eq_tsum F hF hFm hCF hFb χ _ _ (hn _) (hn _)]

end DirichletWeylBound.OriginalOppositeGramIdentity
