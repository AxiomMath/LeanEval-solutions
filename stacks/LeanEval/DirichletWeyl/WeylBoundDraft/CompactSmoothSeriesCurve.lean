module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactSmoothSeriesCurve
open CompactSmoothSeries Function
open scoped ContDiff

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ι → E → F}

omit [ProperSpace E] [CompleteSpace F] in
lemma compact_fderiv (hb : HasCompactBounds (fun i => iteratedFDeriv ℝ 1 (f i))) :
    HasCompactBounds (fun i => fderiv ℝ (f i)) := by
  intro K hK
  obtain ⟨b,hb',h⟩ := hb K hK
  exact ⟨b,hb',fun i p hp => by simpa only [norm_iteratedFDeriv_one] using h i p hp⟩

lemma fderiv_tsum (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i))) (p : E) :
    fderiv ℝ (fun x => ∑' i, f i x) p = ∑' i, fderiv ℝ (f i) p := by
  have hd (i : ι) (x : E) : HasFDerivAt (f i) (fderiv ℝ (f i) x) x :=
    ((hf i).differentiable (by simp)).differentiableAt.hasFDerivAt
  apply (CompactSmoothSeries.hasFDerivAt_tsum hd (compact_fderiv (hb 1)) p ?_).fderiv
  obtain ⟨b,hb',h⟩ := hb 0 {p} isCompact_singleton
  exact hb'.of_norm_bounded (fun i => by simpa only [norm_iteratedFDeriv_zero] using h i p (Set.mem_singleton p))

lemma deriv_comp (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i)))
    {g : ℝ → E} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => ∑' i, f i (g t)) x = ∑' i, deriv (f i ∘ g) x := by
  have hsum := (CompactSmoothSeries.contDiff_tsum hf hb).differentiable (by simp)
  have he : deriv (fun t => ∑' i, f i (g t)) x =
      fderiv ℝ (fun p => ∑' i, f i p) (g x) (deriv g x) :=
    (hsum.differentiableAt.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  rw [he, fderiv_tsum hf hb]
  change (ContinuousLinearMap.apply ℝ F (deriv g x)) (∑' i, fderiv ℝ (f i) (g x)) = _
  rw [(ContinuousLinearMap.apply ℝ F (deriv g x)).map_tsum
    (CompactSmoothSeries.summable (compact_fderiv (hb 1)) (g x))]
  apply tsum_congr
  intro i
  exact (((hf i).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv.symm

lemma second_comp (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i)))
    {g : ℝ → E} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun t => ∑' i, f i (g t)) x = ∑' i, iteratedDeriv 2 (f i ∘ g) x := by
  have hs : ContDiffAt ℝ 2 (fun p => ∑' i, f i p) (g x) :=
    (CompactSmoothSeries.contDiff_tsum hf hb).contDiffAt.of_le (by simp)
  change iteratedDeriv 2 ((fun p => ∑' i, f i p) ∘ g) x = _
  rw [iteratedDeriv_vcomp_two hs hg, CompactSmoothSeries.iteratedFDeriv_tsum hf hb,
    fderiv_tsum hf hb]
  let L₂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F (fun _ => deriv g x)
  let L₁ := ContinuousLinearMap.apply ℝ F (iteratedDeriv 2 g x)
  have h₂ := CompactSmoothSeries.summable (hb 2) (g x)
  have h₁ := CompactSmoothSeries.summable (compact_fderiv (hb 1)) (g x)
  change L₂ (∑' i, iteratedFDeriv ℝ 2 (f i) (g x)) + L₁ (∑' i, fderiv ℝ (f i) (g x)) = _
  rw [L₂.map_tsum h₂, L₁.map_tsum h₁, ← (L₂.summable h₂).tsum_add (L₁.summable h₁)]
  apply tsum_congr
  intro i
  exact (iteratedDeriv_vcomp_two ((hf i).contDiffAt.of_le (by simp)) hg).symm

omit [ProperSpace E] in
lemma summable_second_comp (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i)))
    {g : ℝ → E} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    Summable (fun i => iteratedDeriv 2 (f i ∘ g) x) := by
  have he (i : ι) := iteratedDeriv_vcomp_two ((hf i).contDiffAt.of_le (by simp)) hg
  simp_rw [he]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F (fun _ => deriv g x)).summable
    (CompactSmoothSeries.summable (hb 2) (g x))).add
    ((ContinuousLinearMap.apply ℝ F (iteratedDeriv 2 g x)).summable
      (CompactSmoothSeries.summable (compact_fderiv (hb 1)) (g x)))

end DirichletWeylBound.CompactSmoothSeriesCurve
