module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfCuspCoercivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddGaussianBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfCuspBounds
open TernaryThetaSelectedDilation
open Matrix UpperHalfPlane TernaryThetaMajorant TernaryGaussianLattice
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaCuspCoercivity TernaryThetaGaussianScale TernaryThetaRectangularVectorBounds
open TernaryThetaOddVectorDecay TernaryThetaOddGaussianBound
open scoped MatrixGroups

lemma gaussian_summand_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      Real.exp (-(2*Real.pi*τ.im)*majorant (halfSource (σ • z)) (point M N r w))≤C*z.im^6*tripleWeight (inflate M w) := by
  obtain ⟨c,hc,hco⟩ := TernaryThetaHalfCuspCoercivity.tile_lower σ
  let a := 2*Real.pi*δ*c
  have ha : 0<a := by dsimp [a];positivity
  let d := realParameter M N (representative M N r)
  obtain ⟨C,hC,h⟩ := ternary_bound (show 0<a/2 by positivity)
  refine ⟨Real.exp (a*‖d‖^2)*C,by positivity,?_⟩
  intro z hx hy τ hτ w
  have hy2 : 0<z.im^2 := sq_pos_of_pos z.im_pos
  have hay : 0<a/z.im^2 := div_pos ha hy2
  have h1 : Real.exp (-(2*Real.pi*τ.im)*majorant (halfSource (σ • z)) (point M N r w))≤Real.exp (-(a/z.im^2)*‖point M N r w‖^2) := by
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hτ (nonneg (halfSource (σ • z)) (point M N r w))
    have hz := hco z hx hy (point M N r w)
    have hh : c*‖point M N r w‖^2/z.im^2≤majorant (halfSource (σ • z)) (point M N r w) :=
      (div_le_iff₀ hy2).mpr (by nlinarith [hz])
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi*δ by positivity)
    have hb : (a/z.im^2)*‖point M N r w‖^2≤(2*Real.pi*τ.im)*majorant (halfSource (σ • z)) (point M N r w) := by
      calc
        _ = (2*Real.pi*δ)*(c*‖point M N r w‖^2/z.im^2) := by dsimp [a];ring
        _ ≤ (2*Real.pi*δ)*majorant (halfSource (σ • z)) (point M N r w) := hh'
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht (show 0≤2*Real.pi by positivity)]
    linarith only [hb]
  have h2 := TernaryThetaShiftedGaussian.gaussian_bound N d hay (inflate M w)
  have h3 : Real.exp ((a/z.im^2)*‖d‖^2)≤Real.exp (a*‖d‖^2) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (div_le_self ha.le (one_le_pow₀ hy))
  have h4 : Real.exp (-((a/z.im^2)/2)*‖real (inflate M w)‖^2)≤C*z.im^6*tripleWeight (inflate M w) := by
    convert h z.im hy (inflate M w) using 1
    congr 1
    ring
  have he : point M N r w=d+TernaryThetaPolar.embed (N:ℝ) (real (inflate M w)) := by
    rw [point_eq_shift]
    simp [d,inflate,TernaryThetaPolar.embed,real]
  rw [he] at h1 ⊢
  exact h1.trans (h2.trans (by
    calc
      _ ≤ Real.exp (a*‖d‖^2)*(C*z.im^6*tripleWeight (inflate M w)) :=
        mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by ring))

lemma odd_summand_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      ‖term M N r (halfSource (σ • z)) τ w‖≤C*z.im^6*tripleWeight (inflate M w) := by
  obtain ⟨C,hC,h⟩ := gaussian_summand_bound M N r σ (show 0<δ/2 by positivity)
  let D := 2*(1+1/(Real.pi*δ))
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro z hx hy τ hτ w
  have h1 := norm_test_le hδ (halfSource (σ • z)) τ hτ (point M N r w)
  have h2 := h z hx hy (heightPoint (τ.im/2) (by positivity)) (by simp;linarith) w
  simp only [heightPoint_im] at h2
  have he : 2*Real.pi*(τ.im/2)=Real.pi*τ.im := by ring
  rw [he] at h2
  exact h1.trans (by simpa only [D,mul_assoc] using mul_le_mul_of_nonneg_left h2 hD)

lemma odd_raw_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖raw M N r (halfSource (σ • z)) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := odd_summand_bound M N r σ hδ
  have hs := summable_tripleWeight.comp_injective (inflate_injective M)
  refine ⟨C*(∑'w,tripleWeight (inflate M w)),mul_nonneg hC (tsum_nonneg (fun w=>tripleWeight_nonneg _)),?_⟩
  intro z hx hy τ hτ
  calc
    ‖raw M N r (halfSource (σ • z)) τ‖≤∑'w,‖term M N r (halfSource (σ • z)) τ w‖ :=
      norm_tsum_le_tsum_norm (TernaryThetaRectangularVectorKernel.summable M N r (halfSource (σ • z)) τ).norm
    _≤∑'w,C*z.im^6*tripleWeight (inflate M w) :=
      (TernaryThetaRectangularVectorKernel.summable M N r (halfSource (σ • z)) τ).norm.tsum_le_tsum
        (h z hx hy τ hτ) (hs.mul_left _)
    _=_ := by rw [tsum_mul_left];ring

lemma odd_normalized_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) (H : ℝ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → τ.im≤H →
      ‖normalized M N r (halfSource (σ • z)) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := odd_raw_bound M N r σ hδ
  refine ⟨(max H 0)^(3/2:ℝ)*C,mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hC,?_⟩
  intro z hx hy τ hτ hM
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]
  calc
    _≤(max H 0)^(3/2:ℝ)*(C*z.im^6) :=
      mul_le_mul (Real.rpow_le_rpow τ.im_pos.le (hM.trans (le_max_left _ _)) (by norm_num))
        (h z hx hy τ hτ) (norm_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _)
    _=_ := by ring

lemma even_summand_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      ‖TernaryThetaRectangularEvenKernel.term M N r (halfSource (σ • z)) τ w‖≤
        C*z.im^6*tripleWeight (inflate M w) := by
  simpa only [TernaryThetaRectangularEvenRegularity.norm_term] using gaussian_summand_bound M N r σ hδ

lemma even_raw_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖TernaryThetaRectangularEvenKernel.raw M N r (halfSource (σ • z)) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := even_summand_bound M N r σ hδ
  have hs := summable_tripleWeight.comp_injective (inflate_injective M)
  refine ⟨C*(∑'w,tripleWeight (inflate M w)),mul_nonneg hC (tsum_nonneg (fun w=>tripleWeight_nonneg _)),?_⟩
  intro z hx hy τ hτ
  calc
    ‖TernaryThetaRectangularEvenKernel.raw M N r (halfSource (σ • z)) τ‖≤∑'w,‖TernaryThetaRectangularEvenKernel.term M N r (halfSource (σ • z)) τ w‖ :=
      norm_tsum_le_tsum_norm (TernaryThetaRectangularEvenKernel.summable M N r (halfSource (σ • z)) τ).norm
    _≤∑'w,C*z.im^6*tripleWeight (inflate M w) :=
      (TernaryThetaRectangularEvenKernel.summable M N r (halfSource (σ • z)) τ).norm.tsum_le_tsum
        (h z hx hy τ hτ) (hs.mul_left _)
    _=_ := by rw [tsum_mul_left];ring

lemma even_normalized_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) (H : ℝ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → τ.im≤H →
      ‖TernaryThetaRectangularEvenKernel.normalized M N r (halfSource (σ • z)) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := even_raw_bound M N r σ hδ
  refine ⟨Real.sqrt (max H 0)*C,mul_nonneg (Real.sqrt_nonneg _) hC,?_⟩
  intro z hx hy τ hτ hM
  rw [TernaryThetaRectangularEvenKernel.normalized,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _≤Real.sqrt (max H 0)*(C*z.im^6) :=
      mul_le_mul (Real.sqrt_le_sqrt (hM.trans (le_max_left _ _)))
        (h z hx hy τ hτ) (norm_nonneg _) (Real.sqrt_nonneg _)
    _=_ := by ring

end DirichletWeylBound.TernaryThetaHalfCuspBounds
