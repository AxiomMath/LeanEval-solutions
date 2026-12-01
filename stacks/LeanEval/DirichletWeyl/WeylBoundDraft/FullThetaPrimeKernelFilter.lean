module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeFilter
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernelFilter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeKernelFilter
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceSpace
open TernaryThetaAffineProjectedKernels TernaryThetaSchwartz TernaryThetaOddSchwartz
open FullThetaPrimeFiber FullThetaPrimeKernels FullThetaPrimeTests FullThetaPrimeFilter
open AffinePrimeKernelReindex ThetaPrimeRealScaling
variable (p N : ℕ) [Fact p.Prime] [NeZero N]

omit [NeZero N] in
lemma target_im (b : ZMod (p^2)) (τ : ℍ) : (target N (p^2) b τ).im=(p:ℝ)⁻¹^2*τ.im := by
  simp [target,point_im,inv_pow]

def evenFiltered (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>gaussian z (down p τ) (parameter N v)))) r

def oddFiltered (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>test z (down p τ) (parameter N v)))) r

lemma even_fiber_filter (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),sum N (fun v=>gaussian z (target N (p^2) b τ) (parameter N v)) r)=
      (p:ℂ)^2*sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>gaussian z (down p τ) (parameter N v))) r := by
  have hs (b : ZMod (p^2)) (_ : b∈Finset.univ) := summable_gaussian N r z (target N (p^2) b τ)
  unfold sum FullThetaPrimeMultiplicity.filtered
  rw [←Summable.tsum_finsetSum hs,←tsum_mul_left]
  apply tsum_congr
  intro v
  rw [FullThetaPrimeFilter.gaussian_sum,←AffinePrimeKernelFilter.down_eq]
  simp only [Nat.cast_pow]
  split_ifs <;> simp

lemma odd_fiber_filter (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),sum N (fun v=>test z (target N (p^2) b τ) (parameter N v)) r)=
      (p:ℂ)^2*sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>test z (down p τ) (parameter N v))) r := by
  have hs (b : ZMod (p^2)) (_ : b∈Finset.univ) := summable_test N r z (target N (p^2) b τ)
  unfold sum FullThetaPrimeMultiplicity.filtered
  rw [←Summable.tsum_finsetSum hs,←tsum_mul_left]
  apply tsum_congr
  intro v
  rw [FullThetaPrimeFilter.test_sum,←AffinePrimeKernelFilter.down_eq]
  simp only [Nat.cast_pow]
  split_ifs <;> simp

lemma even_raw_filter (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),evenRaw N r z (target N (p^2) b τ))=(p:ℂ)^2*evenFiltered p N r z τ := by
  unfold evenRaw
  rw [←Finset.sum_apply,←map_sum]
  have he : (∑ b : ZMod (p^2),sum N (fun v=>gaussian z (target N (p^2) b τ) (parameter N v)))=
      (p:ℂ)^2 • sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>gaussian z (down p τ) (parameter N v))) := by
    funext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact even_fiber_filter p N s z τ
  rw [he,map_smul]
  rfl

lemma odd_raw_filter (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),oddRaw N r z (target N (p^2) b τ))=(p:ℂ)^2*oddFiltered p N r z τ := by
  unfold oddRaw
  rw [←Finset.sum_apply,←map_sum]
  have he : (∑ b : ZMod (p^2),sum N (fun v=>test z (target N (p^2) b τ) (parameter N v)))=
      (p:ℂ)^2 • sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>test z (down p τ) (parameter N v))) := by
    funext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact odd_fiber_filter p N s z τ
  rw [he,map_smul]
  rfl

lemma even_up (r : Residues (width N) (period N)) (z τ : ℍ) :
    even N r z (up p τ)=(p:ℂ)*(Real.sqrt τ.im:ℂ)*evenRaw N r z (up p τ) := by
  rw [even_normalized]
  simp only [up,point_im,sqrt_square_scale _ _ (AffinePrimeKernelReindex.positive p).le,
    Complex.ofReal_mul,Complex.ofReal_natCast]

lemma odd_up (r : Residues (width N) (period N)) (z τ : ℍ) :
    odd N r z (up p τ)=(p:ℂ)^3*((τ.im^(3/2:ℝ):ℝ):ℂ)*oddRaw N r z (up p τ) := by
  rw [odd_normalized]
  simp only [up,point_im,threeHalf_square_scale _ _ (AffinePrimeKernelReindex.positive p).le τ.im_pos.le,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]

lemma even_target_sum (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),even N r z (target N (p^2) b τ))=
      (p:ℂ)*(Real.sqrt τ.im:ℂ)*evenFiltered p N r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [even_normalized,target_im,sqrt_inverse_square _ _ (AffinePrimeKernelReindex.positive p),
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,←Finset.mul_sum,even_raw_filter]
  field_simp

lemma odd_target_sum (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ b : ZMod (p^2),odd N r z (target N (p^2) b τ))=
      (p:ℂ)⁻¹*((τ.im^(3/2:ℝ):ℝ):ℂ)*oddFiltered p N r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [odd_normalized,target_im,threeHalf_inverse_square _ _ (AffinePrimeKernelReindex.positive p) τ.im_pos.le,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,
    ←Finset.mul_sum,odd_raw_filter]
  field_simp

end DirichletWeylBound.FullThetaPrimeKernelFilter
