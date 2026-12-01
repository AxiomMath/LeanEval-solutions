module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UniformCompactFourier
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

variable {V P : Type*} [NormedAddCommGroup V]

/-- The common compact support of the genuine spatial family. -/
theorem compact_slice {F : V × P → ℂ} {L : Set V} (hL : IsCompact L)
    (hz : ∀ p x, x ∉ L → F (x,p) = 0) (p : P) :
    HasCompactSupport (fun x => F (x,p)) := by
  apply HasCompactSupport.of_support_subset_isCompact hL
  intro x hx
  by_contra h
  exact hx (hz p x h)

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- All actual spatial jet integrals are uniformly bounded on a compact parameter set. -/
theorem uniform_integral_jets {F : V × P → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set V} {K : Set P} (hL : IsCompact L) (hK : IsCompact K)
    (hz : ∀ p x, x ∉ L → F (x,p) = 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ N, ∀ p ∈ K,
      (∫ x, ‖iteratedFDeriv ℝ k (fun y => F (y,p)) x‖) ≤ C := by
  have hj (k : ℕ) := JointSmoothIntegral.contDiff_partial_jets hF k
  have hc : Continuous (fun z : V × P =>
      ∑ k ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ k (fun y => F (y,z.2)) z.1‖) :=
    continuous_finsetSum _ (fun k _ => (hj k).continuous.norm)
  obtain ⟨C,hC⟩ := (hL.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(volume L).toReal * max C 0, by positivity, ?_⟩
  intro k hk p hp
  have hs : ContDiff ℝ ∞ (fun y => F (y,p)) := hF.comp (contDiff_id.prodMk contDiff_const)
  let f : SchwartzMap V ℂ := (compact_slice hL hz p).toSchwartzMap hs
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ k (fun y => F (y,p)) x‖) := by
    change Integrable (fun x => ‖iteratedFDeriv ℝ k (f : V → ℂ) x‖)
    simpa only [pow_zero,one_mul] using f.integrable_pow_mul_iteratedFDeriv (μ := volume) 0 k
  have ht : tsupport (fun y => F (y,p)) ⊆ L :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hz p x hn)) hL.isClosed
  have hzero (x : V) (hx : x ∉ L) : iteratedFDeriv ℝ k (fun y => F (y,p)) x = 0 := by
    by_contra hn
    exact hx (ht (support_iteratedFDeriv_subset k hn))
  calc
    _ = ∫ x in L, ‖iteratedFDeriv ℝ k (fun y => F (y,p)) x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx,norm_zero])).symm
    _ ≤ ∫ _x : V in L, max C 0 := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hL.measure_lt_top.ne) hL.measurableSet
      intro x hx
      have hb : ‖iteratedFDeriv ℝ k (fun y => F (y,p)) x‖ ≤
          ∑ j ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ j (fun y => F (y,p)) x‖ :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (fun y => F (y,p)) x‖)
          (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : k < N+1))
      exact hb.trans ((le_abs_self _).trans ((hC (x,p) ⟨hx,hp⟩).trans (le_max_left _ _)))
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl

/-- The actual Fourier estimate has a constant uniform over compact parameter sets. -/
theorem uniform_fourier_pow {F : V × P → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set V} {K : Set P} (hL : IsCompact L) (hK : IsCompact K)
    (hz : ∀ p x, x ∉ L → F (x,p) = 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N, ∀ p ∈ K, ∀ ξ : V,
      ‖ξ‖^k * ‖𝓕 (fun x => F (x,p)) ξ‖ ≤ C := by
  obtain ⟨D,hD,hbound⟩ := uniform_integral_jets hF hL hK hz N
  refine ⟨2^N*((N+1 : ℕ) : ℝ)*D+1,by positivity,?_⟩
  intro k hk p hp ξ
  have hs : ContDiff ℝ ∞ (fun y => F (y,p)) := hF.comp (contDiff_id.prodMk contDiff_const)
  let f : SchwartzMap V ℂ := (compact_slice hL hz p).toSchwartzMap hs
  have hf := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) hs
    (fun i j _ _ => f.integrable_pow_mul_iteratedFDeriv (μ := volume) i j)
    (k := 0) (n := k) (by simp) (by simp) ξ
  simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,
    Finset.range_one,Finset.singleton_product,Finset.sum_map,Function.Embedding.sectR_apply] at hf
  calc
    _ ≤ 2^k * ∑ j ∈ Finset.range (k+1), ∫ x, ‖iteratedFDeriv ℝ j (fun y => F (y,p)) x‖ := by
      convert hf using 1
      rfl
    _ ≤ 2^k * ∑ _j ∈ Finset.range (k+1), D := by
      gcongr with j hj
      exact hbound j (by have := Finset.mem_range.mp hj; omega) p hp
    _ ≤ 2^N*((N+1 : ℕ) : ℝ)*D := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [← mul_assoc]
      gcongr
      norm_num
    _ ≤ _ := by linarith

/-- Rapid Fourier decay derived from actual jets, not from an assumed uniform Schwartz bound. -/
theorem uniform_fourier_decay {F : V × P → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set V} {K : Set P} (hL : IsCompact L) (hK : IsCompact K)
    (hz : ∀ p x, x ∉ L → F (x,p) = 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ ξ : V,
      (1+‖ξ‖)^N * ‖𝓕 (fun x => F (x,p)) ξ‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := uniform_fourier_pow hF hL hK hz N
  refine ⟨2^N*C,by positivity,?_⟩
  intro p hp ξ
  by_cases hξ : ‖ξ‖ ≤ 1
  · have h0 : ‖𝓕 (fun x => F (x,p)) ξ‖ ≤ C := by simpa using hb 0 (Nat.zero_le N) p hp ξ
    calc
      _ ≤ 2^N * ‖𝓕 (fun x => F (x,p)) ξ‖ := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by positivity)
  · have h1 : 1 ≤ ‖ξ‖ := le_of_lt (lt_of_not_ge hξ)
    calc
      _ ≤ (2*‖ξ‖)^N * ‖𝓕 (fun x => F (x,p)) ξ‖ := by gcongr; linarith
      _ = 2^N * (‖ξ‖^N * ‖𝓕 (fun x => F (x,p)) ξ‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb N le_rfl p hp ξ) (by positivity)

end DirichletWeylBound.UniformCompactFourier
