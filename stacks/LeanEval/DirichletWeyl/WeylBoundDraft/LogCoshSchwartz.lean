module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogCoshLaplace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogCoshSchwartz
open Complex MeasureTheory LogCoshLaplace
open scoped SchwartzMap ContDiff

def jet (c : ℝ) (g : 𝓢(ℝ,ℂ)) : ℕ → ℕ → ℝ → ℂ
  | 0,j => packet j c g
  | k+1,j => fun r => (j:ℂ)*jet c g k j r-jet c g k (j+1) r

lemma hasDerivAt_jet (c : ℝ) (g : 𝓢(ℝ,ℂ)) (k j : ℕ) (r : ℝ) :
    HasDerivAt (jet c g k j) (jet c g (k+1) j r) r := by
  induction k generalizing j with
  | zero => exact hasDerivAt_packet j c g r
  | succ k ih => exact ((ih j).const_mul (j:ℂ)).sub (ih (j+1))

lemma iteratedDeriv_packet (c : ℝ) (g : 𝓢(ℝ,ℂ)) (k j : ℕ) :
    iteratedDeriv k (packet j c g) = jet c g k j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    exact (hasDerivAt_jet c g k j r).deriv

lemma smooth_packet (c : ℝ) (g : 𝓢(ℝ,ℂ)) (j : ℕ) : ContDiff ℝ ∞ (packet j c g) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k hk
  rw [iteratedDeriv_packet]
  intro r
  exact (hasDerivAt_jet c g k j r).differentiableAt

/-- Explicit differentiated-integral recurrence preserves every weighted bound. -/
theorem weighted_jet (N k j : ℕ) {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ))
    (hg : (∫v:ℝ,g v)=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, (1+|r|)^N*‖jet c g k j r‖ ≤ C := by
  induction k generalizing j with
  | zero => exact weighted N j hc g hg
  | succ k ih =>
    obtain ⟨A,hA,hAb⟩ := ih j
    obtain ⟨B,hB,hBb⟩ := ih (j+1)
    refine ⟨(j:ℝ)*A+B,add_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) hB,fun r => ?_⟩
    have ht : ‖jet c g (k+1) j r‖ ≤ (j:ℝ)*‖jet c g k j r‖+‖jet c g k (j+1) r‖ := by
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_natCast])
    calc
      _ ≤ (1+|r|)^N*((j:ℝ)*‖jet c g k j r‖+‖jet c g k (j+1) r‖) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by nlinarith [hAb r, hBb r, mul_le_mul_of_nonneg_left (hAb r) (Nat.cast_nonneg j : (0:ℝ)≤j)]

/-- The genuine hyperbolic Laplace integral on logarithmic scale is a Schwartz function. -/
def profile {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ)) (hg : (∫v:ℝ,g v)=0) : 𝓢(ℝ,ℂ) where
  toFun := packet 0 c g
  smooth' := smooth_packet c g 0
  decay' N k := by
    obtain ⟨C,hC,hB⟩ := weighted_jet N k 0 hc g hg
    refine ⟨C,fun r => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_packet, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) (by linarith) N)
      (norm_nonneg _)).trans (hB r)

lemma profile_apply {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ)) (hg : (∫v:ℝ,g v)=0) (r : ℝ) :
    profile hc g hg r = SchwartzCoshCancellation.laplace c g (Real.exp r) := packet_zero c g r

end DirichletWeylBound.LogCoshSchwartz
