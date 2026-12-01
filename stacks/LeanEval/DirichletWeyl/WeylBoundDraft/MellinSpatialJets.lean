module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuantitativeMellinJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinSpatialJets
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff
variable {d : ℕ}

/-- The fixed exponential coefficient of the actual logarithmic Mellin pullback. -/
def weight (σ : Fin d → ℝ) (u : Space d) : ℝ := Real.exp (-∑ i, σ i*u i)

theorem contDiff_joint_weight : ContDiff ℝ ∞ (fun p : Space d × (Fin d → ℝ) => weight p.2 p.1) := by
  have hsum : ContDiff ℝ ∞ (fun p : Space d × (Fin d → ℝ) => ∑ i, p.2 i*p.1 i) :=
    ContDiff.sum (fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd).mul
      ((contDiff_coordinate i).comp contDiff_fst))
  exact hsum.neg.exp

/-- Compactness bounds only the fixed exponential coefficients, independently of the profile f. -/
theorem exists_weight_jet_bound {L : Set (Space d)} {K : Set (Fin d → ℝ)}
    (hL : IsCompact L) (hK : IsCompact K) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j ≤ N, ∀ σ ∈ K, ∀ u ∈ L,
      ‖iteratedFDeriv ℝ j (weight σ) u‖ ≤ A := by
  have hc : Continuous (fun p : Space d × (Fin d → ℝ) =>
      ∑ j ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ j (weight p.2) p.1‖) :=
    continuous_finsetSum _ (fun j _ => (JointSmoothIntegral.contDiff_partial_jets contDiff_joint_weight j).continuous.norm)
  obtain ⟨C,hC⟩ := (hL.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro j hj σ hσ u hu
  calc
    _ ≤ ∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i (weight σ) u‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i (weight σ) u‖| := le_abs_self _
    _ ≤ C := hC (u,σ) ⟨hu,hσ⟩
    _ ≤ _ := le_max_left _ _

/-- Pointwise spatial-jet control of the genuine logarithmic pullback, with the constant chosen before f and B. -/
theorem exists_logJet_bound (a b : Fin d → ℝ) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℂ), ContDiff ℝ ∞ f →
      Function.support f ⊆ box a b → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ j ≤ N, ∀ σ ∈ K, ∀ u ∈ box (fun i => -Real.log (b i)) (fun i => -Real.log (a i)),
        ‖iteratedFDeriv ℝ j (logPullback f σ) u‖ ≤ C*B := by
  let L := box (fun i => -Real.log (b i)) (fun i => -Real.log (a i))
  have hL : IsCompact L := isCompact_box _ _
  obtain ⟨D,hD,hg⟩ := CompactJetBounds.exists_jet_bound contDiff_expPoint hL N
  obtain ⟨A,hA,hw⟩ := exists_weight_jet_bound hL hK N
  let coeff (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k+1),
    (k.choose i : ℝ)*A*(Nat.factorial (k-i):ℝ)*D^(k-i)
  have hc (k : ℕ) : 0 ≤ coeff k := by dsimp [coeff]; positivity
  let C : ℝ := 1+∑ k ∈ Finset.range (N+1), coeff k
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f hf hs B hB hb j hj σ hσ u hu
  have hbglobal := CompactJetBounds.jet_bound_global (isCompact_box a b).isClosed hs hB N hb
  have hcomp (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k (f ∘ expPoint) u‖ ≤ (Nat.factorial k : ℝ)*B*D^k := by
    apply norm_iteratedFDeriv_comp_le hf contDiff_expPoint (by simp) u
    · intro i hi; exact hbglobal i (hi.trans hk) _
    · intro i hi hik
      calc
        _ ≤ D := hg i (hik.trans hk) u hu
        _ = D^1 := by simp
        _ ≤ D^i := pow_le_pow_right₀ hD hi
  have hweight : ContDiff ℝ ∞ (weight σ) :=
    contDiff_joint_weight.comp (contDiff_id.prodMk contDiff_const)
  have hmul := norm_iteratedFDeriv_smul_le hweight (hf.comp contDiff_expPoint) u (n := j) (by simp)
  have hcoeff : coeff j ≤ C := by
    have h := Finset.single_le_sum (fun k _ => hc k) (Finset.mem_range.mpr (by omega : j < N+1))
    dsimp [C]
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*‖iteratedFDeriv ℝ i (weight σ) u‖*
        ‖iteratedFDeriv ℝ (j-i) (f ∘ expPoint) u‖ := hmul
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*A*((Nat.factorial (j-i):ℝ)*B*D^(j-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := by have := Finset.mem_range.mp hi; omega
      have hji : j-i ≤ N := (Nat.sub_le j i).trans hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw i hiN σ hσ u hu) (by positivity))
        (hcomp (j-i) hji) (norm_nonneg _) (by positivity)
    _ = coeff j*B := by
      dsimp only [coeff]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ C*B := mul_le_mul_of_nonneg_right hcoeff hB

/-- Finite spatial sup-jet bounds give actual L1 log-jet bounds uniformly over a compact real-part set. -/
theorem exists_logJet_integral_bound (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℂ), ContDiff ℝ ∞ f →
      Function.support f ⊆ box a b → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ j ≤ N, ∀ σ ∈ K, (∫ u : Space d, ‖iteratedFDeriv ℝ j (logPullback f σ) u‖) ≤ C*B := by
  obtain ⟨D,hD,hbound⟩ := exists_logJet_bound a b hK N
  let L := box (fun i => -Real.log (b i)) (fun i => -Real.log (a i))
  have hL : IsCompact L := isCompact_box _ _
  refine ⟨(volume L).toReal*D+1,by positivity,?_⟩
  intro f hf hs B hB hb j hj σ hσ
  let g : SchwartzMap (Space d) ℂ := logSchwartz hf ha hs σ
  have hi : Integrable (fun u : Space d => ‖iteratedFDeriv ℝ j (logPullback f σ) u‖) := by
    change Integrable (fun u => ‖iteratedFDeriv ℝ j (g : Space d → ℂ) u‖)
    simpa only [pow_zero,one_mul] using g.integrable_pow_mul_iteratedFDeriv (μ := volume) 0 j
  have ht : tsupport (logPullback f σ) ⊆ L := closure_minimal (support_logPullback ha hs σ) hL.isClosed
  have hz (u : Space d) (hu : u ∉ L) : iteratedFDeriv ℝ j (logPullback f σ) u = 0 := by
    by_contra hn
    exact hu (ht (support_iteratedFDeriv_subset j hn))
  calc
    _ = ∫ u in L, ‖iteratedFDeriv ℝ j (logPullback f σ) u‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by rw [hz u hu,norm_zero])).symm
    _ ≤ ∫ _u : Space d in L, D*B := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hL.measure_lt_top.ne) hL.measurableSet
      intro u hu
      exact hbound f hf hs B hB hb j hj σ hσ u hu
    _ = (volume L).toReal*(D*B) := by rw [setIntegral_const,smul_eq_mul]; rfl
    _ ≤ ((volume L).toReal*D+1)*B := by nlinarith

/-- Uniform true radial Mellin decay controlled by finitely many actual spatial derivatives of f. -/
theorem exists_vertical_bound (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℂ), ContDiff ℝ ∞ f →
      Function.support f ⊆ box a b → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ σ ∈ K, ∀ t : Space d, (1+‖t‖)^N*‖verticalSpectrum f σ t‖ ≤ C*B := by
  obtain ⟨D,hD,hbound⟩ := exists_logJet_integral_bound a b ha hK N
  refine ⟨(1+2*π)^N*4^N*(N+1 : ℕ)*D,by positivity,?_⟩
  intro f hf hs B hB hb σ hσ t
  have h := QuantitativeMellinJets.vertical_bound hf ha hs σ N (mul_nonneg hD.le hB)
    (fun j hj => hbound f hf hs B hB hb j hj σ hσ) t
  simpa only [mul_assoc] using h

end DirichletWeylBound.MellinSpatialJets
