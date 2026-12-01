module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetZRegularity
open UpperHalfPlane TernaryThetaCoordinates TernaryThetaPartialDerivatives
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaPolar
open Set
open scoped ContDiff

lemma scalarTerm_logPoint (p : ℝ × ℝ) (u v : ℝ) (w : Fin 3 → ℝ) :
    scalarTerm (logPoint p) u v w =
      (TernaryThetaZGaussian.gaussian p v w : ℂ) * Complex.exp (uFactor w * (u : ℂ)) := by
  unfold scalarTerm TernaryThetaZGaussian.gaussian vFactor
  rw [majorant_logPoint, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma contDiff_scalarTerm (u v : ℝ) (w : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun p => scalarTerm (logPoint p) u v w) := by
  simp_rw [scalarTerm_logPoint]
  exact ((Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (TernaryThetaZGaussian.exponent_contDiff v w))).mul contDiff_const).of_le (by simp)

lemma norm_iterated_scalarTerm (n : ℕ) (p : ℝ × ℝ) (u v : ℝ) (w : Fin 3 → ℝ) :
    ‖iteratedFDeriv ℝ n (fun q => scalarTerm (logPoint q) u v w) p‖ ≤
      ‖iteratedFDeriv ℝ n (fun q => TernaryThetaZGaussian.gaussian q v w) p‖ := by
  let A := Complex.exp (uFactor w * (u : ℂ))
  have hA : ‖A‖ = 1 := by simp [A, uFactor, Complex.norm_exp]
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro r
    change ‖r • A‖ ≤ 1 * ‖r‖
    rw [norm_smul, hA, mul_one, one_mul]
  have hf : ContDiff ℝ ⊤ (fun q => TernaryThetaZGaussian.gaussian q v w) :=
    Real.contDiff_exp.comp (TernaryThetaZGaussian.exponent_contDiff v w)
  have he : (fun q => scalarTerm (logPoint q) u v w) =
      L ∘ (fun q => TernaryThetaZGaussian.gaussian q v w) := by
    funext q
    rw [scalarTerm_logPoint]
    rfl
  rw [he]
  exact (L.norm_iteratedFDeriv_comp_left (n:=n) (x:=p) hf.contDiffAt (by simp)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))

lemma summable_point_gaussian (N : ℕ) [NeZero N] (r : Residues N) {a : ℝ} (ha : 0 < a) :
    Summable (fun w => Real.exp (-a * ‖point N r w‖ ^ 2)) := by
  simp_rw [point_eq_shift]
  exact TernaryThetaShiftedGaussian.summable_gaussian N _ ha

lemma summable_point_polynomial (N : ℕ) [NeZero N] (r : Residues N)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (fun w => (1 + ‖point N r w‖) ^ k * Real.exp (-a * ‖point N r w‖ ^ 2)) := by
  obtain ⟨C,hC,h⟩ := TernaryThetaSchwartz.gaussian_weight_bound (show 0 < a/2 by positivity) k
  apply ((summable_point_gaussian N r (show 0 < a/2 by positivity)).mul_left C).of_nonneg_of_le
    (fun _ => by positivity)
  intro w
  have h' := h ‖point N r w‖
  rw [abs_of_nonneg (norm_nonneg _)] at h'
  calc
    _ = ((1 + ‖point N r w‖) ^ k * Real.exp (-(a/2) * ‖point N r w‖ ^ 2)) *
        Real.exp (-(a/2) * ‖point N r w‖ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le

/-- All actual coset z derivatives have compactly uniform summable bounds. -/
lemma compact_derivative_bounds (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds
      (fun w => iteratedFDeriv ℝ n (fun p => term N r (logPoint p) τ w)) := by
  intro K hK
  obtain ⟨a,C,ha,hC,h⟩ := TernaryThetaZGaussian.compact_bound hK τ.im_pos le_rfl n
  refine ⟨(fun w => C * ((1 + ‖point N r w‖) ^ (2*n) * Real.exp (-a * ‖point N r w‖ ^ 2))),
    (summable_point_polynomial N r ha (2*n)).mul_left C, ?_⟩
  intro w p hp
  exact (norm_iterated_scalarTerm n p τ.re τ.im (point N r w)).trans
    (by simpa only [mul_assoc] using h p hp τ.im ⟨le_rfl,le_rfl⟩ (point N r w))

lemma contDiff_raw (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    ContDiff ℝ ∞ (fun p => raw N r (logPoint p) τ) :=
  CompactSmoothSeries.contDiff_tsum
    (fun w => contDiff_scalarTerm τ.re τ.im (point N r w)) (compact_derivative_bounds N r τ)

/-- Genuine termwise Frechet differentiation of the actual infinite coset series. -/
lemma iteratedFDeriv_raw (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (n : ℕ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ n (fun q => raw N r (logPoint q) τ) p =
      ∑' w, iteratedFDeriv ℝ n (fun q => term N r (logPoint q) τ w) p :=
  congrFun (CompactSmoothSeries.iteratedFDeriv_tsum
    (fun w => contDiff_scalarTerm τ.re τ.im (point N r w)) (compact_derivative_bounds N r τ) n) p

lemma contDiff_normalized (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    ContDiff ℝ ∞ (fun p => normalized N r (logPoint p) τ) :=
  contDiff_const.mul (contDiff_raw N r τ)

end DirichletWeylBound.TernaryThetaCosetZRegularity
