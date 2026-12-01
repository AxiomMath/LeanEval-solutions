module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddGaussianBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineOddBounds
open UpperHalfPlane Complex Set Matrix
open TernaryThetaAffineFinite (finite finite_norm)
open TernaryThetaLattice TernaryThetaAffineOddFinite TernaryGaussianLattice
open TernaryThetaOddSchwartz TernaryThetaOddGaussianBound TernaryThetaOddVectorDecay
open TernaryThetaGaussianScale
open scoped MatrixGroups

variable {q : ℕ} [NeZero q]

def indexedTerm (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) : ℂ :=
  term χ z τ (parameter (q*q) w)

lemma raw_eq (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ z τ=∑'w : Fin 3→ℤ,indexedTerm χ z τ w :=
  ((tripleEquiv (q*q)).tsum_eq (term χ z τ)).symm

lemma summable_indexed (χ : DirichletCharacter ℂ q) (z τ : ℍ) : Summable (indexedTerm χ z τ) :=
  (summable_term χ z τ).comp_injective (tripleEquiv (q*q)).injective

/-- The actual ramified character is bounded by the original positive theta Gaussian at half height. -/
lemma norm_le_even (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0<δ)
    (z τ : ℍ) (hτ : δ≤τ.im) (w : Fin 3→ℤ) :
    ‖indexedTerm χ z τ w‖≤(2*(1+1/(Real.pi*δ)))*
      ‖TernaryThetaCosetKernel.term (q*q) 0 z (heightPoint (τ.im/2) (by positivity)) w‖ := by
  have h1 : ‖indexedTerm χ z τ w‖≤‖test z τ (real (parameter (q*q) w).val)‖ := by
    rw [indexedTerm,term,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (finite_norm χ _)
  have h2 := norm_test_le hδ z τ hτ (real (parameter (q*q) w).val)
  apply h1.trans (h2.trans_eq ?_)
  rw [TernaryThetaCosetKernel.norm_term,TernaryThetaCosetRegularity.point_zero,heightPoint_im]
  congr 3
  ring

lemma uniform_bound (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖indexedTerm χ z τ w‖≤b w := by
  obtain ⟨b,hb,h⟩ := TernaryThetaCosetKernel.uniform_bound (q*q) 0 hK (show 0<δ/2 by positivity)
  let D := 2*(1+1/(Real.pi*δ))
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨fun w=>D*b w,hb.mul_left D,?_⟩
  intro z hz τ hτ w
  exact (norm_le_even χ hδ z τ hτ w).trans (mul_le_mul_of_nonneg_left
    (h z hz (heightPoint (τ.im/2) (by positivity)) (by simp;linarith) w) hD)

lemma cusp_summand_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → ∀w : Fin 3→ℤ,
      ‖indexedTerm χ (σ • z) τ w‖≤C*z.im^6*tripleWeight w := by
  obtain ⟨C,hC,h⟩ := TernaryThetaCuspBound.summand_bound (q*q) 0 σ (show 0<δ/2 by positivity)
  let D := 2*(1+1/(Real.pi*δ))
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro z hx hy τ hτ w
  exact (norm_le_even χ hδ (σ • z) τ hτ w).trans (by
    simpa only [D,mul_assoc] using mul_le_mul_of_nonneg_left
      (h z hx hy (heightPoint (τ.im/2) (by positivity)) (by simp;linarith) w) hD)

lemma cusp_raw_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖raw χ (σ • z) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := cusp_summand_bound χ σ hδ
  refine ⟨C*(∑'w,tripleWeight w),mul_nonneg hC (tsum_nonneg tripleWeight_nonneg),?_⟩
  intro z hx hy τ hτ
  rw [raw_eq]
  calc
    _≤∑'w,‖indexedTerm χ (σ • z) τ w‖ := norm_tsum_le_tsum_norm (summable_indexed χ (σ • z) τ).norm
    _≤∑'w,C*z.im^6*tripleWeight w := (summable_indexed χ (σ • z) τ).norm.tsum_le_tsum
      (h z hx hy τ hτ) (summable_tripleWeight.mul_left _)
    _=_ := by rw [tsum_mul_left];ring

end DirichletWeylBound.TernaryThetaAffineOddBounds
