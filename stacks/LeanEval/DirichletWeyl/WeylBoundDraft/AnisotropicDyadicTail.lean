module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDyadicShell
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace DirichletWeylBound.AnisotropicDyadicTail
open AnisotropicDyadicShell

/-- A fourth-power tail and a finite-interval mean of exponent at most two imply
an actual untruncated integrable product, with the original width exponent. -/
theorem integrable_bound {ε W A B : ℝ} (hε : ε≤1) (hW : 1≤W) (hA : 0≤A) (hB : 0≤B)
    {f h : ℝ → ℂ} (hf : AEStronglyMeasurable f) (hh : Continuous h)
    (hb : ∀R : ℝ,1≤R → (∫y in Icc (-R) R,‖h y‖)≤B*R^(1+ε))
    (hfg : ∀y : ℝ,‖f y‖≤A*‖h y‖/(1+|y|/W)^4) :
    Integrable f ∧ (∫y : ℝ,‖f y‖)≤(64/3:ℝ)*A*B*W^(1+ε) := by
  have hWp : 0<W := by linarith
  let c : ℕ → ℝ := fun n => A*(16/((2:ℝ)^n)^4)
  let b : ℕ → ℝ := fun n => 16*A*B*W^(1+ε)*(1/4:ℝ)^n
  have hc (n : ℕ) : 0≤c n := by dsimp [c];positivity
  have hbox (n : ℕ) : IntegrableOn (fun y => c n*‖h y‖) (box W n) :=
    (hh.norm.const_mul (c n)).integrableOn_Icc
  have hp (n : ℕ) (y : ℝ) (hy : y∈shell W n) : ‖f y‖≤c n*‖h y‖ := by
    calc
      _ ≤ (A*‖h y‖)*(1/(1+|y|/W)^4) := (hfg y).trans_eq (by ring)
      _ ≤ (A*‖h y‖)*(16/((2:ℝ)^n)^4) :=
        mul_le_mul_of_nonneg_left (tail hWp hy) (by positivity)
      _ = _ := by dsimp [c];ring
  have hfi (n : ℕ) : IntegrableOn f (shell W n) := by
    apply ((hbox n).mono_set (shell_subset W n)).mono' hf.restrict
    filter_upwards [ae_restrict_mem (measurable_shell W n)] with y hy
    exact hp n y hy
  have hi_bound (n : ℕ) : (∫y in shell W n,‖f y‖)≤b n := by
    calc
      _ ≤ ∫y in shell W n,c n*‖h y‖ :=
        setIntegral_mono_on (hfi n).norm ((hbox n).mono_set (shell_subset W n))
          (measurable_shell W n) (hp n)
      _ ≤ ∫y in box W n,c n*‖h y‖ := setIntegral_mono_set (hbox n)
        (Filter.Eventually.of_forall (fun y=>mul_nonneg (hc n) (norm_nonneg _)))
        (Filter.Eventually.of_forall (fun y hy=>shell_subset W n hy))
      _ = c n*(∫y in box W n,‖h y‖) := integral_const_mul _ _
      _ ≤ c n*(B*((2:ℝ)^n*W)^(1+ε)) := mul_le_mul_of_nonneg_left
        (hb _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hW)) (hc n)
      _ ≤ b n := by
        have h := mul_le_mul_of_nonneg_left (decay_growth hWp.le hε n) (mul_nonneg hA hB)
        refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
        · dsimp only [c]; ring
        · dsimp only [b]; ring
  have hbs : Summable b :=
    (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖<1)).summable.mul_left _
  have hsum : Summable (fun n => ∫y in shell W n,‖f y‖) :=
    hbs.of_nonneg_of_le (fun n=>integral_nonneg (fun y=>norm_nonneg _)) hi_bound
  have hfi' := integrableOn_iUnion_of_summable_integral_norm hfi hsum
  have hi : Integrable f := by simpa only [cover hWp,integrableOn_univ] using hfi'
  refine ⟨hi,?_⟩
  calc
    _ = ∑'n,∫y in shell W n,‖f y‖ := by
      rw [←integral_iUnion (measurable_shell W) (disjoint_shell W)
        (by simpa only [cover hWp,integrableOn_univ] using hi.norm),cover hWp,setIntegral_univ]
    _ ≤ ∑'n,b n := hsum.tsum_le_tsum hi_bound hbs
    _ = _ := by
      simp only [b,tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖<1)]
      ring

end DirichletWeylBound.AnisotropicDyadicTail
