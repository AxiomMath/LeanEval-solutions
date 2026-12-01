module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeFiber
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernelReindex
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeTests
open UpperHalfPlane OnePoint PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaSelectedDilation
open FullThetaPrimeDual FullThetaPrimeBranch FullThetaPrimeFiber
open TernaryThetaSchwartz TernaryThetaOddSchwartz ThetaPrimeRealScaling ThetaSourceAffineTests
variable (N : ℕ) [NeZero N]

omit [NeZero N] in
lemma gaussian_point (r : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3→ℤ) :
    gaussian z τ (parameter N (FullThetaPrimeFiber.point N r w).val)=
      TernaryThetaRectangularEvenKernel.term (width N) (period N) r (halfSource z) τ w :=
  gaussian_dilate z τ _

omit [NeZero N] in
lemma test_point (r : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3→ℤ) :
    test z τ (parameter N (FullThetaPrimeFiber.point N r w).val)=
      TernaryThetaRectangularVectorKernel.term (width N) (period N) r (halfSource z) τ w :=
  test_dilate z τ _

lemma summable_gaussian (r : Residues (width N) (period N)) (z τ : ℍ) :
    Summable (fun v : Fiber N r=>gaussian z τ (parameter N v.val)) := by
  apply (equivalence N r).summable_iff.mp
  exact (TernaryThetaRectangularEvenKernel.summable (width N) (period N) r (halfSource z) τ).congr
    (fun w=>(gaussian_point N r z τ w).symm)

lemma summable_test (r : Residues (width N) (period N)) (z τ : ℍ) :
    Summable (fun v : Fiber N r=>test z τ (parameter N v.val)) := by
  apply (equivalence N r).summable_iff.mp
  exact (TernaryThetaRectangularVectorKernel.summable (width N) (period N) r (halfSource z) τ).congr
    (fun w=>(test_point N r z τ w).symm)

lemma even_raw (r : Residues (width N) (period N)) (z τ : ℍ) :
    sum N (fun v=>gaussian z τ (parameter N v)) r=
      TernaryThetaRectangularEvenKernel.raw (width N) (period N) r (halfSource z) τ := by
  rw [sum_point]
  exact tsum_congr (gaussian_point N r z τ)

lemma odd_raw (r : Residues (width N) (period N)) (z τ : ℍ) :
    sum N (fun v=>test z τ (parameter N v)) r=
      TernaryThetaRectangularVectorKernel.raw (width N) (period N) r (halfSource z) τ := by
  rw [sum_point]
  exact tsum_congr (test_point N r z τ)

omit [NeZero N] in
lemma parameter_smul (s : ℤ) (v : Fin 3→ℤ) : parameter N (s • v)=(s:ℝ) • parameter N v := by
  ext j
  fin_cases j <;> simp [parameter_formula] <;> ring

variable (p : ℕ) [Fact p.Prime]

lemma dilation_infty (v : Fin 3→ℤ) :
    dilation p (parameter N v)=(p:ℝ)⁻¹ • parameter N (backward p N v ∞) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  ext j
  fin_cases j <;> simp [dilation,parameter_formula,backward] <;> field_simp

lemma translation_coe (b : ZMod p) (v : Fin 3→ℤ) :
    translation b.val (dilation (p:ℝ)⁻¹ (parameter N v))=
      (p:ℝ)⁻¹ • parameter N (backward p N v (b : Index p)) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  ext j
  fin_cases j <;> simp [translation,dilation,parameter_formula,backward] <;> field_simp <;> ring

lemma gaussian_source (i : Index p) (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian (PrimeHeckeAction.real p i • z) τ (parameter N v)=
      gaussian z τ ((p:ℝ)⁻¹ • parameter N (backward p N v i)) := by
  induction i using OnePoint.rec with
  | infty => rw [ThetaPrimeSourceTests.point_infty,gaussian_dilation,dilation_infty]
  | coe b => rw [ThetaPrimeSourceTests.point_coe,gaussian_dilation,gaussian_translation,translation_coe]

lemma test_source (i : Index p) (z τ : ℍ) (v : Fin 3→ℤ) :
    test (PrimeHeckeAction.real p i • z) τ (parameter N v)=
      test z τ ((p:ℝ)⁻¹ • parameter N (backward p N v i)) := by
  induction i using OnePoint.rec with
  | infty => rw [ThetaPrimeSourceTests.point_infty,test_dilation,dilation_infty]
  | coe b => rw [ThetaPrimeSourceTests.point_coe,test_dilation,test_translation,translation_coe]

omit [NeZero N] in
lemma gaussian_down (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z τ ((p:ℝ)⁻¹ • parameter N v)=gaussian z (AffinePrimeKernelReindex.down p τ) (parameter N v) :=
  gaussian_smul _ (inv_ne_zero (ThetaPrimeSourceTests.positive p).ne') _ _ _

omit [NeZero N] in
lemma test_down (z τ : ℍ) (v : Fin 3→ℤ) :
    test z τ ((p:ℝ)⁻¹ • parameter N v)=(p:ℂ)⁻¹*test z (AffinePrimeKernelReindex.down p τ) (parameter N v) := by
  simpa only [AffinePrimeKernelReindex.down,Complex.ofReal_inv,Complex.ofReal_natCast] using
    test_smul (p:ℝ)⁻¹ (inv_ne_zero (ThetaPrimeSourceTests.positive p).ne') z τ (parameter N v)

omit [NeZero N] in
lemma gaussian_up (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian z τ ((p:ℝ) • parameter N v)=gaussian z (AffinePrimeKernelReindex.up p τ) (parameter N v) :=
  gaussian_smul _ (ThetaPrimeSourceTests.positive p).ne' _ _ _

omit [NeZero N] in
lemma test_up (z τ : ℍ) (v : Fin 3→ℤ) :
    test z τ ((p:ℝ) • parameter N v)=(p:ℂ)*test z (AffinePrimeKernelReindex.up p τ) (parameter N v) := by
  simpa only [AffinePrimeKernelReindex.up,Complex.ofReal_natCast] using
    test_smul (p:ℝ) (ThetaPrimeSourceTests.positive p).ne' z τ (parameter N v)

omit [NeZero N] in
lemma parameter_scale_cancel (v : Fin 3→ℤ) : (p:ℝ)⁻¹ • parameter N ((p:ℤ) • v)=parameter N v := by
  rw [parameter_smul,Int.cast_natCast,←mul_smul,inv_mul_cancel₀ (ThetaPrimeSourceTests.positive p).ne',one_smul]

end DirichletWeylBound.FullThetaPrimeTests
