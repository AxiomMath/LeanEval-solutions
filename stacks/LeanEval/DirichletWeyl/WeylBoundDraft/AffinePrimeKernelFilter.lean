module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernelReindex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffinePrimeKernelFilter
open UpperHalfPlane AffinePrimeSupport AffinePrimeKernels AffinePrimeKernelReindex
open ThetaPrimeQuadraticFilter TernaryThetaSchwartz TernaryThetaOddSchwartz
open TernaryTraceZero TernaryGaussianLattice ThetaPrimeRealScaling
variable (p : ℕ) [Fact p.Prime]

lemma down_eq (τ : ℍ) : down p τ=point ((p^2:ℕ):ℝ)⁻¹ (inv_pos.mpr (ThetaPrimeQuadraticFilter.positive (p^2))) 0 τ := by
  apply UpperHalfPlane.ext
  simp [down,point,inv_pow]

lemma target_im (b : ZMod (p^2)) (τ : ℍ) : (target (p^2) b τ).im=(p:ℝ)⁻¹^2*τ.im := by
  simp [target,point_im,inv_pow]

variable (N : ℕ) (r : ZMod (2*N))

def evenFiltered (z τ : ℍ) : ℂ :=
  ∑'v : Fiber N r,if (p:ℤ)^2∣quadratic v.val then gaussian z (down p τ) (real v.val) else 0
def oddFiltered (z τ : ℍ) : ℂ :=
  ∑'v : Fiber N r,if (p:ℤ)^2∣quadratic v.val then test z (down p τ) (real v.val) else 0

lemma even_raw_filter (z τ : ℍ) :
    (∑ b : ZMod (p^2),evenRaw N r z (target (p^2) b τ))=(p:ℂ)^2*evenFiltered p N r z τ := by
  have hs (b : ZMod (p^2)) (_ : b∈Finset.univ) := summable_gaussian N r z (target (p^2) b τ)
  unfold evenRaw evenFiltered
  rw [←Summable.tsum_finsetSum hs,←tsum_mul_left]
  apply tsum_congr
  intro v
  rw [ThetaPrimeQuadraticFilter.gaussian_sum,←down_eq]
  simp only [Nat.cast_pow]
  split_ifs <;> simp

lemma odd_raw_filter [NeZero N] (z τ : ℍ) :
    (∑ b : ZMod (p^2),oddRaw N r z (target (p^2) b τ))=(p:ℂ)^2*oddFiltered p N r z τ := by
  have hs (b : ZMod (p^2)) (_ : b∈Finset.univ) := summable_test N r z (target (p^2) b τ)
  unfold oddRaw oddFiltered
  rw [←Summable.tsum_finsetSum hs,←tsum_mul_left]
  apply tsum_congr
  intro v
  rw [ThetaPrimeQuadraticFilter.test_sum,←down_eq]
  simp only [Nat.cast_pow]
  split_ifs <;> simp

lemma even_up (z τ : ℍ) :
    even N r z (up p τ)=(p:ℂ)*(Real.sqrt τ.im:ℂ)*evenRaw N r z (up p τ) := by
  rw [even]
  simp only [up,point_im,sqrt_square_scale _ _ (AffinePrimeKernelReindex.positive p).le,
    Complex.ofReal_mul,Complex.ofReal_natCast]

lemma odd_up (z τ : ℍ) :
    odd N r z (up p τ)=(p:ℂ)^3*((τ.im^(3/2:ℝ):ℝ):ℂ)*oddRaw N r z (up p τ) := by
  rw [odd]
  simp only [up,point_im,threeHalf_square_scale _ _ (AffinePrimeKernelReindex.positive p).le τ.im_pos.le,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]

lemma even_target_sum (z τ : ℍ) :
    (∑ b : ZMod (p^2),even N r z (target (p^2) b τ))=
      (p:ℂ)*(Real.sqrt τ.im:ℂ)*evenFiltered p N r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [even,target_im,sqrt_inverse_square _ _ (AffinePrimeKernelReindex.positive p),
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,←Finset.mul_sum,even_raw_filter]
  field_simp

lemma odd_target_sum [NeZero N] (z τ : ℍ) :
    (∑ b : ZMod (p^2),odd N r z (target (p^2) b τ))=
      (p:ℂ)⁻¹*((τ.im^(3/2:ℝ):ℝ):ℂ)*oddFiltered p N r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [odd,target_im,threeHalf_inverse_square _ _ (AffinePrimeKernelReindex.positive p) τ.im_pos.le,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,
    ←Finset.mul_sum,odd_raw_filter]
  field_simp

end DirichletWeylBound.AffinePrimeKernelFilter
