module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryGaussianLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPolar

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaShiftedGaussian
open TernaryGaussianLattice TernaryThetaPolar

lemma norm_embed_lower (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    ‖real w‖≤‖embed (N:ℝ) (real w)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hN : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  fin_cases i
  · exact norm_le_pi_norm (embed (N:ℝ) (real w)) 0
  · exact norm_le_pi_norm (embed (N:ℝ) (real w)) 1
  · have h := norm_le_pi_norm (embed (N:ℝ) (real w)) 2
    change ‖(N:ℝ)*(w 2:ℝ)‖≤_ at h
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N)] at h
    change ‖(w 2:ℝ)‖≤_
    nlinarith [norm_nonneg (w 2:ℝ)]

lemma shifted_lower (N : ℕ) [NeZero N] (d : Fin 3→ℝ) (w : Fin 3→ℤ) :
    ‖real w‖^2≤2*‖d+embed (N:ℝ) (real w)‖^2+2*‖d‖^2 := by
  have h : ‖real w‖≤‖d+embed (N:ℝ) (real w)‖+‖d‖ := by
    apply (norm_embed_lower N w).trans
    have ht := norm_sub_le (d+embed (N:ℝ) (real w)) d
    simpa only [add_sub_cancel_left] using ht
  nlinarith [norm_nonneg (real w),norm_nonneg (d+embed (N:ℝ) (real w)),norm_nonneg d,
    sq_nonneg (‖d+embed (N:ℝ) (real w)‖-‖d‖)]

lemma gaussian_bound (N : ℕ) [NeZero N] (d : Fin 3→ℝ) {a : ℝ} (ha : 0<a) (w : Fin 3→ℤ) :
    Real.exp (-a*‖d+embed (N:ℝ) (real w)‖^2)≤
      Real.exp (a*‖d‖^2)*Real.exp (-(a/2)*‖real w‖^2) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (shifted_lower N d w) ha.le]

lemma summable_gaussian (N : ℕ) [NeZero N] (d : Fin 3→ℝ) {a : ℝ} (ha : 0<a) :
    Summable (fun w : Fin 3→ℤ => Real.exp (-a*‖d+embed (N:ℝ) (real w)‖^2)) := by
  apply ((TernaryGaussianLattice.gaussian (show 0<a/2 by positivity)).mul_left (Real.exp (a*‖d‖^2))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le)
  exact gaussian_bound N d ha

end DirichletWeylBound.TernaryThetaShiftedGaussian
