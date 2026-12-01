module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.SchwartzCompactCutoff
open ScalarSchwartzOperator
open FourierLogLaplacian (D)

def scale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
def cut (n : ℕ) (x : ℝ) : ℂ := ShortSmallCutoff.cutoff (scale n*x)

lemma scale_pos (n : ℕ) : 0<scale n := by unfold scale; positivity
lemma scale_le_one (n : ℕ) : scale n≤1 := by
  rw [scale,inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  ShortSmallCutoff.smooth.comp (contDiff_const.mul contDiff_id)

lemma cut_compact (n : ℕ) : HasCompactSupport (cut n) :=
  ShortSmallCutoff.compact.comp_homeomorph (Homeomorph.mulLeft₀ (scale n) (scale_pos n).ne')

def approx (g : SchwartzMap ℝ ℂ) (n : ℕ) : CompactTest :=
  ofFunction (fun x => cut n x*g x) ((cut_smooth n).mul (g.smooth ⊤))
    (cut_compact n).mul_right

lemma approx_apply (g : SchwartzMap ℝ ℂ) (n : ℕ) (x : ℝ) :
    (approx g n).val x=cut n x*g x := rfl

/-- Uniform bounds on every fixed finite family of true cutoff derivatives. -/
lemma derivative_bound (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ n j, j≤k → ∀ x, ‖iteratedDeriv j (cut n) x‖≤C := by
  obtain ⟨C,hC,hb⟩ := ShortSmallCutoff.exists_derivative_bound k
  refine ⟨C,hC,fun n j hj x => ?_⟩
  change ‖iteratedDeriv j (fun x => ShortSmallCutoff.cutoff (scale n*x)) x‖≤C
  rw [iteratedDeriv_comp_const_smul (ShortSmallCutoff.smooth.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (scale_pos n).le j)]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (scale_pos n).le (scale_le_one n))
    (norm_nonneg _)).trans (by simpa using hb j hj (scale n*x))

/-- The cutoff eventually equals one on a neighborhood of each fixed point. -/
lemma eventually_local_one (x : ℝ) : ∀ᶠ n : ℕ in atTop, cut n =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : |x|<(n : ℝ)+1 := by exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  have hnb : ∀ᶠ y in 𝓝 x, |y|<(n : ℝ)+1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hxn
  filter_upwards [hnb] with y hy
  apply ShortSmallCutoff.one
  rw [abs_mul,abs_of_pos (scale_pos n),scale]
  exact (inv_mul_le_iff₀ (by positivity : 0<(n : ℝ)+1)).mpr (by simpa only [mul_one] using hy.le)

lemma eventually_approx (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((approx g n).val : ℝ → ℂ) =ᶠ[𝓝 x] g := by
  filter_upwards [eventually_local_one x] with n hn
  filter_upwards [hn] with y hy
  rw [approx_apply,hy,one_mul]

/-- Actual Schwartz derivative iterates. -/
def jet : ℕ → SchwartzMap ℝ ℂ → SchwartzMap ℝ ℂ
  | 0,g => g
  | k+1,g => D (jet k g)

lemma jet_apply (k : ℕ) (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    jet k g x=iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change D (jet k g) x=_
    rw [FourierLogLaplacian.D_apply,iteratedDeriv_succ]
    exact congrArg (fun f : ℝ → ℂ => deriv f x) (funext ih)

lemma eventually_jet (k : ℕ) (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, jet k (approx g n).val x=jet k g x := by
  filter_upwards [eventually_approx g x] with n hn
  simpa only [jet_apply] using hn.iteratedDeriv_eq k

end DirichletWeylBound.SchwartzCompactCutoff
