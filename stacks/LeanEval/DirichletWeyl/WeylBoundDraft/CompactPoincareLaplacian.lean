module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactPoincareLaplacian
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen ConformalLaplacian MobiusLaplacian
open Complex Filter
open scoped Topology ContDiff

theorem hypLap_zero : hypLap (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
  funext z
  have hD (v : ℂ) : D (fun _ : ℂ => (0 : ℂ)) v = fun _ => 0 := by
    funext w
    change fderiv ℝ (fun _ : ℂ => (0 : ℂ)) w v = 0
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
  simp only [hypLap, lap, hD, add_zero, neg_zero, mul_zero]

theorem tsupport_hypLap_subset (f : ℂ → ℂ) : tsupport (hypLap f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra hn
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  change f =ᶠ[𝓝 z] (fun _ => 0) at he
  have h0 := hypLap_congr he
  rw [hypLap_zero] at h0
  exact hz h0

theorem support_hypLap {f : ℂ → ℂ} (hs : SeedSupport f) : SeedSupport (hypLap f) :=
  ⟨hs.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_hypLap_subset f),
    (tsupport_hypLap_subset f).trans hs.2⟩

theorem smooth_hypLap {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hypLap f) := by
  apply ContDiff.mul
  · exact (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).pow 2
  · exact ((smooth_D (smooth_D hf 1) 1).add (smooth_D (smooth_D hf I) I)).neg

/-- Literal Laplacian commutes with finite sums of actual smooth terms. -/
theorem hypLap_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    hypLap (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, hypLap (f i) z := by
  have hs : ContDiffAt ℝ 2 (fun w => ∑ i ∈ s, f i w) z := ContDiffAt.sum hf
  have hH (v : ℂ) := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℂ => L ![v,v])
    (iteratedFDeriv_fun_sum_apply hf)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sum_apply] at hH
  rw [hypLap, lap, DD_eq_hessian hs 1, DD_eq_hessian hs I, hH 1, hH I,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hypLap, lap, DD_eq_hessian (hf i hi) 1, DD_eq_hessian (hf i hi) I]

/-- The actual Laplacian of the full sum equals the genuine Poincaré sum of the seed Laplacian. -/
theorem hypLap_chart (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) {z : ℂ} (hz : z ∈ upper) :
    hypLap (chart q φ) z = chart q (hypLap φ) z := by
  obtain ⟨s, hloc⟩ := chart_finite_locally q hs hz
  have he := LocallyFiniteDerivatives.tsum_eventually_eq_sum hloc
  rw [show chart q φ = (fun w => ∑' g, term q φ g (UpperHalfPlane.ofComplex w)) from rfl,
    hypLap_congr he, hypLap_sum s _ (fun g _ => contDiffAt_term q (hφ.of_le (by simp)) g hz)]
  change (∑ g ∈ s, hypLap (fun w => term q φ g (UpperHalfPlane.ofComplex w)) z) =
    ∑' g, term q (hypLap φ) g (UpperHalfPlane.ofComplex z)
  simp_rw [hypLap_term q hφ _ hz]
  symm
  apply tsum_eq_sum
  intro g hg
  rw [← hypLap_term q hφ g hz]
  have he0 : (fun w => term q φ g (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 z] fun _ => 0 :=
    hloc.mono (fun _ hw => hw g hg)
  rw [hypLap_congr he0, hypLap_zero]

end DirichletWeylBound.CompactPoincareLaplacian
