module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseQuadraticJets
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseLogScaleJets
open TriplePhaseStationaryGaussian TripleStationaryMoments TriplePhaseQuadraticJets

/-- The finite sum of actual Fourier moments needed for a logarithmic scale jet. -/
def momentSum (H : SchwartzMap Vector ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), moment H (2*j)

lemma momentSum_nonneg (H : SchwartzMap Vector ℂ) (n : ℕ) : 0 ≤ momentSum H n :=
  Finset.sum_nonneg (fun _ _ => moment_nonneg _ _)

lemma moment_le_sum (H : SchwartzMap Vector ℂ) {i n : ℕ} (hi : i ≤ n) :
    moment H (2*i) ≤ momentSum H n :=
  Finset.single_le_sum (fun _ _ => moment_nonneg _ _) (Finset.mem_range.mpr (by omega))

/-- Spatial derivative masses through order 2n+4 bound the complete finite Fourier-moment sum. -/
theorem exists_momentSum_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ 2*n+4, TriplePhaseStationaryMoment.derivativeMass H i ≤ B) →
      momentSum H n ≤ C*B := by
  choose C hC hb using (fun j : ℕ => exists_moment_bound (2*j))
  have hs : 0 ≤ ∑ j ∈ Finset.range (n+1), C j := Finset.sum_nonneg (fun j _ => (hC j).le)
  refine ⟨1 + ∑ j ∈ Finset.range (n+1), C j, by linarith, ?_⟩
  intro H B hB hmass
  calc
    momentSum H n ≤ ∑ j ∈ Finset.range (n+1), C j*B := by
      apply Finset.sum_le_sum
      intro j hj
      exact hb j H B hB (fun i hi => hmass i (by have := Finset.mem_range.mp hj; omega))
    _ = (∑ j ∈ Finset.range (n+1), C j)*B := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by nlinarith

/-- Real exponential derivatives retain the exponential scale exactly. -/
lemma norm_exp_jet (c u : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => Real.exp (c*u)) u‖ = |c|^n * Real.exp (c*u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_reciprocal_jet (a u : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => a*Real.exp (-u)) u‖ = |a| * Real.exp (-u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field]
  have he : (fun u : ℝ => Real.exp (-u)) = fun u : ℝ => Real.exp ((-1)*u) := by
    funext u; congr 1; ring
  rw [he, iteratedDeriv_exp_const_mul]
  simp

/-- Exact reciprocal-scale composition: all logarithmic jets are bounded independently of scale u≥0. -/
theorem norm_composed_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ)
    (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => profile s H (a*Real.exp (-u))) u‖ ≤
      (n.factorial : ℝ) * momentSum H n * (max 1 |a|)^n := by
  have hf := contDiff_profile hs H
  have hg : ContDiff ℝ ∞ (fun u : ℝ => a*Real.exp (-u)) := by fun_prop
  apply norm_iteratedFDeriv_comp_le hf hg (by simp) u
  · intro i hi
    exact (norm_profile_jet hs H i _).trans (moment_le_sum H hi)
  · intro i hi _
    rw [norm_reciprocal_jet]
    calc
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (abs_nonneg _)
      _ ≤ max 1 |a| := by simp
      _ = (max 1 |a|)^1 := by simp
      _ ≤ (max 1 |a|)^i := pow_le_pow_right₀ (le_max_left _ _) hi

/-- An explicit finite coefficient for Gaussian-prefactor logarithmic differentiation. -/
def coefficient (n : ℕ) (a κ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * |κ|^i *
    ((n-i).factorial : ℝ) * (max 1 |a|)^(n-i)

lemma coefficient_nonneg (n : ℕ) (a κ : ℝ) : 0 ≤ coefficient n a κ := by
  unfold coefficient
  positivity

/-- Gaussian decay survives every logarithmic derivative of the reciprocal-phase integral. -/
theorem norm_weighted_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ)
    (a κ : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => Real.exp (κ*u) • profile s H (a*Real.exp (-u))) u‖ ≤
      coefficient n a κ * momentSum H n * Real.exp (κ*u) := by
  have hf : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (κ*u)) := by fun_prop
  have hg : ContDiff ℝ ∞ (fun u : ℝ => profile s H (a*Real.exp (-u))) :=
    (contDiff_profile hs H).comp (by fun_prop)
  have hcomp (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun u : ℝ => profile s H (a*Real.exp (-u))) u‖ ≤
        (j.factorial : ℝ) * momentSum H n * (max 1 |a|)^j := by
    apply (norm_composed_jet hs H a j hu).trans
    gcongr
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => moment_nonneg H (2*i))
  apply (norm_iteratedFDeriv_smul_le hf hg u (n := n) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (|κ|^i * Real.exp (κ*u)) *
        (((n-i).factorial : ℝ) * momentSum H n * (max 1 |a|)^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_exp_jet]
      gcongr
      exact hcomp (n-i) (Nat.sub_le n i)
    _ = coefficient n a κ * momentSum H n * Real.exp (κ*u) := by
      unfold coefficient
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

end DirichletWeylBound.TriplePhaseLogScaleJets
