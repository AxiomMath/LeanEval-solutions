module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspCoercivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaGaussianScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCuspBound
open Matrix UpperHalfPlane TernaryThetaMajorant TernaryGaussianLattice TernaryThetaDual
open TernaryThetaCosetArithmetic TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaCuspCoercivity TernaryThetaGaussianScale TernaryThetaShiftedGaussian
open scoped MatrixGroups

lemma summand_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      ‖term N r (σ • z) τ w‖≤C*z.im^6*tripleWeight w := by
  obtain ⟨c,hc,hco⟩ := tile_lower σ
  let a := 2*Real.pi*δ*c
  have ha : 0<a := by dsimp [a];positivity
  let d := realParameter N (representative N r)
  obtain ⟨C,hC,h⟩ := ternary_bound (show 0<a/2 by positivity)
  refine ⟨Real.exp (a*‖d‖^2)*C,by positivity,?_⟩
  intro z hx hy τ hτ w
  have hy2 : 0<z.im^2 := sq_pos_of_pos z.im_pos
  have hay : 0<a/z.im^2 := div_pos ha hy2
  have h1 : ‖term N r (σ • z) τ w‖≤Real.exp (-(a/z.im^2)*‖point N r w‖^2) := by
    rw [norm_term]
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hτ (nonneg (σ • z) (point N r w))
    have hz := hco z hx hy (point N r w)
    have hh : c*‖point N r w‖^2/z.im^2≤majorant (σ • z) (point N r w) :=
      (div_le_iff₀ hy2).mpr (by nlinarith [hz])
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi*δ by positivity)
    have hb : (a/z.im^2)*‖point N r w‖^2≤(2*Real.pi*τ.im)*majorant (σ • z) (point N r w) := by
      calc
        _ = (2*Real.pi*δ)*(c*‖point N r w‖^2/z.im^2) := by dsimp [a];ring
        _ ≤ (2*Real.pi*δ)*majorant (σ • z) (point N r w) := hh'
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht (show 0≤2*Real.pi by positivity)]
    linarith only [hb]
  have h2 := gaussian_bound N d hay w
  have h3 : Real.exp ((a/z.im^2)*‖d‖^2)≤Real.exp (a*‖d‖^2) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (div_le_self ha.le (one_le_pow₀ hy))
  have h4 : Real.exp (-((a/z.im^2)/2)*‖real w‖^2)≤C*z.im^6*tripleWeight w := by
    convert h z.im hy w using 1
    congr 1
    ring
  rw [point_eq_shift] at h1
  exact h1.trans (h2.trans (by
    calc
      _ ≤ Real.exp (a*‖d‖^2)*(C*z.im^6*tripleWeight w) :=
        mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by ring))

/-- Polynomial height growth on every actual integral cusp tile, uniform in positive τ-height. -/
lemma raw_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖raw N r (σ • z) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := summand_bound N r σ hδ
  refine ⟨C*(∑'w,tripleWeight w),mul_nonneg hC (tsum_nonneg tripleWeight_nonneg),?_⟩
  intro z hx hy τ hτ
  calc
    ‖raw N r (σ • z) τ‖ ≤ ∑'w,‖term N r (σ • z) τ w‖ := norm_tsum_le_tsum_norm (TernaryThetaCosetKernel.summable_norm N r (σ • z) τ)
    _ ≤ ∑'w,C*z.im^6*tripleWeight w :=
      (TernaryThetaCosetKernel.summable_norm N r (σ • z) τ).tsum_le_tsum
        (h z hx hy τ hτ) (summable_tripleWeight.mul_left _)
    _ = _ := by rw [tsum_mul_left];ring

/-- The literal sqrt(Im τ) normalization is retained in the compact-τ cusp bound. -/
lemma normalized_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) (M : ℝ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → τ.im≤M →
      ‖normalized N r (σ • z) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := raw_bound N r σ hδ
  refine ⟨Real.sqrt M*C,by positivity,?_⟩
  intro z hx hy τ hτ hM
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt M*(C*z.im^6) :=
      mul_le_mul (Real.sqrt_le_sqrt hM) (h z hx hy τ hτ) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

end DirichletWeylBound.TernaryThetaCuspBound
