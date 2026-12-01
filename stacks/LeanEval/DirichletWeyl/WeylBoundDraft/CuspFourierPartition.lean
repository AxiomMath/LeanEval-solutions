module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanFold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierPartition
open Complex MeasureTheory Filter HorizontalMeanPartition CuspFourierPhase
open scoped ContDiff Topology

/-- Actual compact horizontal Fourier cutoff, with its full integer phase. -/
def amplitude (n : ℤ) (x : ℝ) : ℂ := phase n x * (cutoff x : ℂ)

theorem smooth_amplitude (n : ℤ) : ContDiff ℝ ∞ (amplitude n) :=
  (CuspFourierPhase.smooth n).mul (Complex.ofRealCLM.contDiff.comp smooth_cutoff)

theorem support_amplitude (n : ℤ) : tsupport (amplitude n) ⊆ Set.Icc (0:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact support_cutoff (subset_tsupport cutoff (fun hz => hx (by simp [amplitude,hz])))

theorem compact_amplitude (n : ℤ) : HasCompactSupport (amplitude n) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (support_amplitude n)

theorem amplitude_add_one (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    amplitude n x + amplitude n (x+1) = phase n x := by
  dsimp [amplitude]
  rw [periodic n x, ← mul_add, ← Complex.ofReal_add, cutoff_add_one hx,
    Complex.ofReal_one, mul_one]

/-- Differentiate the exact partition identity twice: no omitted cutoff derivative terms. -/
theorem second_add_one (n : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv (amplitude n)) x + deriv (deriv (amplitude n)) (x+1) =
      frequency n ^ 2 * phase n x := by
  have he : (fun t => amplitude n t + amplitude n (t+1)) =ᶠ[𝓝 x] phase n := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact amplitude_add_one n ⟨ht.1.le,ht.2.le⟩
  have hd (t : ℝ) := ((smooth_amplitude n).differentiable (by simp) t).hasDerivAt
  have hdd (t : ℝ) := (((smooth_amplitude n).of_le (by simp) :
    ContDiff ℝ 2 (amplitude n)).differentiable_deriv_two t).hasDerivAt
  have h1 : deriv (fun t => amplitude n t + amplitude n (t+1)) =
      fun t => deriv (amplitude n) t + deriv (amplitude n) (t+1) := by
    funext t
    simpa only [one_smul, mul_one, Pi.add_def, Function.comp_def, id_eq] using
      ((hd t).add ((hd (t+1)).scomp t ((hasDerivAt_id t).add_const 1))).deriv
  have h2 := he.deriv.deriv.eq_of_nhds
  rw [h1, second_phase] at h2
  have h3 := ((hdd x).add ((hdd (x+1)).scomp x ((hasDerivAt_id x).add_const 1))).deriv
  simp only [one_smul] at h3
  exact h3.symm.trans h2

/-- Reuse the actual two-interval folding theorem after normalizing by a nonvanishing phase. -/
theorem twisted_full_fold (a e F : ℝ → ℂ) (c : ℂ)
    (he : Function.Periodic e 1) (hne : ∀ x, e x ≠ 0) (hF : Function.Periodic F 1)
    (ha : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x + a (x+1) = c * e x)
    (hs : Function.support a ⊆ Set.Icc (0:ℝ) 2)
    (hi : Integrable (fun x => a x * F x)) :
    (∫ x : ℝ, a x * F x) = c * ∫ x in (0:ℝ)..1, e x * F x := by
  have hid : (fun x => a x / e x * (e x * F x)) = fun x => a x * F x := by
    funext x
    field_simp [hne x]
  have hp : Function.Periodic (fun x => e x * F x) 1 := by
    intro x
    change e (x+1) * F (x+1) = e x * F x
    rw [he x,hF x]
  have hsum : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x/e x + a (x+1)/e (x+1) = c := by
    intro x hx
    rw [he x, ← add_div, ha x hx, mul_div_cancel_right₀ c (hne x)]
  have hs' : Function.support (fun x => a x/e x) ⊆ Set.Icc (0:ℝ) 2 := by
    intro x hx
    apply hs
    intro hz
    exact hx (by simp [hz])
  have ht := HorizontalMeanFold.full_fold (fun x => a x/e x) (fun x => e x*F x)
    c hp hsum hs' (hid.symm ▸ hi)
  rwa [hid] at ht

end DirichletWeylBound.CuspFourierPartition
