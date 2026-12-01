module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeMultiplicity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPrimeSourceTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPrimeQuadraticFilter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffinePrimeKernelReindex
open UpperHalfPlane AffinePrimeSupport AffinePrimeKernels AffinePrimeMultiplicity
open PrimeHeckeRepresentatives TernaryGaussianLattice TernaryThetaSchwartz TernaryThetaOddSchwartz
open ThetaPrimeRealScaling TernaryTraceZero
variable (p : ℕ) [Fact p.Prime]

lemma positive : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos

def down (τ : ℍ) : ℍ := point ((p:ℝ)⁻¹^2) (sq_pos_of_ne_zero (inv_ne_zero (positive p).ne')) 0 τ
def up (τ : ℍ) : ℍ := point ((p:ℝ)^2) (sq_pos_of_ne_zero (positive p).ne') 0 τ

lemma gaussian_down (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z τ ((p:ℝ)⁻¹ • real v)=gaussian z (down p τ) (real v) :=
  gaussian_smul _ (inv_ne_zero (positive p).ne') _ _ _

lemma test_down (z τ : ℍ) (v : Fin 3→ℤ) :
    test z τ ((p:ℝ)⁻¹ • real v)=(p:ℂ)⁻¹*test z (down p τ) (real v) := by
  simpa only [down,Complex.ofReal_inv,Complex.ofReal_natCast] using
    test_smul (p:ℝ)⁻¹ (inv_ne_zero (positive p).ne') z τ (real v)

lemma gaussian_up (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z τ ((p:ℝ) • real v)=gaussian z (up p τ) (real v) :=
  gaussian_smul _ (positive p).ne' _ _ _

lemma test_up (z τ : ℍ) (v : Fin 3→ℤ) :
    test z τ ((p:ℝ) • real v)=(p:ℂ)*test z (up p τ) (real v) := by
  simpa only [up,Complex.ofReal_natCast] using test_smul (p:ℝ) (positive p).ne' z τ (real v)

lemma real_scale_cancel (v : Fin 3→ℤ) : (p:ℝ)⁻¹ • real ((p:ℤ) • v)=real v := by
  ext j
  simp [real,inv_mul_cancel_left₀ (positive p).ne']

omit [Fact p.Prime] in
lemma real_scale (v : Fin 3→ℤ) : real ((p:ℤ) • v)=(p:ℝ) • real v := by
  ext j
  simp [real]

variable {N : ℕ} (h : p.Coprime (2*N)) (r : ZMod (2*N))

def evenTwistRaw (z τ : ℍ) : ℂ := ∑'v : Fiber N r,character p v.val*gaussian z τ (real v.val)
def oddTwistRaw (z τ : ℍ) : ℂ := ∑'v : Fiber N r,character p v.val*test z τ (real v.val)

lemma even_raw_source (hp2 : p≠2) (z τ : ℍ) :
    (∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ)=
      (∑'u : Fiber N (residuePerm p h r),if (p:ℤ)^2∣quadratic u.val then gaussian z (down p τ) (real u.val) else 0)+
      evenTwistRaw p r z τ+(p:ℂ)*evenRaw N ((residuePerm p h).symm r) z (up p τ) := by
  let f : Fiber N (residuePerm p h r)→ℂ := fun u=>gaussian z τ ((p:ℝ)⁻¹ • real u.val)
  have hf : Summable f := by
    simpa only [f,gaussian_down] using summable_gaussian N (residuePerm p h r) z (down p τ)
  have he := sum_formula p h hp2 r f hf
  have hl : (∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ)=
      ∑ i : Index p,∑'v : Fiber N r,f (AffinePrimeReindex.image p h r i v) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply tsum_congr
    intro v
    exact ThetaPrimeSourceTests.gaussian_source p i z τ v.val
  rw [hl,he]
  congr 1
  · congr 1
    · apply tsum_congr
      intro u
      simp only [f,gaussian_down]
    · apply tsum_congr
      intro w
      change character p w.val*gaussian z τ ((p:ℝ)⁻¹ • real ((p:ℤ) • w.val))=_
      rw [real_scale_cancel]
  · congr 1
    apply tsum_congr
    intro v
    change gaussian z τ ((p:ℝ)⁻¹ • real ((p:ℤ) • ((p:ℤ) • v.val)))=_
    rw [real_scale_cancel,real_scale,gaussian_up]

lemma odd_raw_source [NeZero N] (hp2 : p≠2) (z τ : ℍ) :
    (∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ)=
      (p:ℂ)⁻¹*(∑'u : Fiber N (residuePerm p h r),if (p:ℤ)^2∣quadratic u.val then test z (down p τ) (real u.val) else 0)+
      oddTwistRaw p r z τ+(p:ℂ)^2*oddRaw N ((residuePerm p h).symm r) z (up p τ) := by
  let f : Fiber N (residuePerm p h r)→ℂ := fun u=>test z τ ((p:ℝ)⁻¹ • real u.val)
  have hf : Summable f := by
    simpa only [f,test_down] using (summable_test N (residuePerm p h r) z (down p τ)).mul_left (p:ℂ)⁻¹
  have he := sum_formula p h hp2 r f hf
  have hl : (∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ)=
      ∑ i : Index p,∑'v : Fiber N r,f (AffinePrimeReindex.image p h r i v) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply tsum_congr
    intro v
    exact ThetaPrimeSourceTests.test_source p i z τ v.val
  rw [hl,he]
  congr 1
  · congr 1
    · rw [←tsum_mul_left]
      apply tsum_congr
      intro u
      dsimp [f]
      split_ifs <;> simp only [test_down,mul_zero]
    · apply tsum_congr
      intro w
      change character p w.val*test z τ ((p:ℝ)⁻¹ • real ((p:ℤ) • w.val))=_
      rw [real_scale_cancel]
  · simp_rw [f]
    have hv (v : Fiber N ((residuePerm p h).symm r)) :
        test z τ ((p:ℝ)⁻¹ • real (scale p h (scaleTo p h r v)).val)=
        (p:ℂ)*test z (up p τ) (real v.val) := by
      change test z τ ((p:ℝ)⁻¹ • real ((p:ℤ) • ((p:ℤ) • v.val)))=_
      rw [real_scale_cancel,real_scale,test_up]
    simp_rw [hv,tsum_mul_left]
    dsimp [oddRaw]
    ring

end DirichletWeylBound.AffinePrimeKernelReindex
