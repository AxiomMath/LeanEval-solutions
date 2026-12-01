module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSourceReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRealOverlap

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddSchwartz
open UpperHalfPlane Matrix TernaryTraceZero TernaryThetaMajorant TernaryThetaCoordinates
open TernaryThetaPartialDerivatives TernaryThetaSourceReflection
open scoped MatrixGroups SchwartzMap

def negativeBase (w : Fin 3 → ℝ) : ℝ := w 1-w 2

/-- Oriented negative coordinate of the literal tracezero quadratic space. -/
def negative (z : ℍ) (w : Fin 3 → ℝ) : ℝ := negativeBase (conjugate z.toSL2R⁻¹ w)

lemma negative_formula (z : ℍ) (w : Fin 3 → ℝ) :
    negative z w=(w 1+2*z.re*w 0-z.re^2*w 2)/z.im-z.im*w 2 := by
  rw [negative,conjugate_toSL2R_inv]
  rfl

lemma negativeBase_stabilizer (g : SL(2,ℝ)) (hg : g • UpperHalfPlane.I=UpperHalfPlane.I)
    (w : Fin 3 → ℝ) : negativeBase (conjugate g w)=negativeBase w := by
  obtain ⟨ha,hb⟩ := stabilizer_entries g hg
  have hd : g 1 1^2+g 1 0^2=1 := by
    have h := g.property
    rw [Matrix.det_fin_two,ha,hb] at h
    nlinarith
  calc
    _=(g 1 1^2+g 1 0^2)*negativeBase w := by simp [negativeBase,conjugate,ha,hb];ring
    _=_ := by rw [hd,one_mul]

/-- The odd real test remains genuinely scalar under the connected source action. -/
lemma negative_invariant (g : SL(2,ℝ)) (z : ℍ) (w : Fin 3 → ℝ) :
    negative (g • z) (conjugate g w)=negative z w := by
  let k : SL(2,ℝ) := (g • z).toSL2R⁻¹*g*z.toSL2R
  have hk : k • UpperHalfPlane.I=UpperHalfPlane.I := by
    dsimp [k]
    rw [mul_smul,mul_smul,toSL2R_smul_I]
    exact inv_smul_eq_iff.mpr (toSL2R_smul_I (g • z)).symm
  have h := negativeBase_stabilizer k hk (conjugate z.toSL2R⁻¹ w)
  simpa only [negative,k,←conjugate_mul,mul_assoc,mul_inv_cancel,mul_one] using h

lemma negative_neg (z : ℍ) (w : Fin 3 → ℝ) : negative z (-w)= -negative z w := by
  simp [negative_formula]
  ring

/-- Crucially, the coset-preserving reflection is not the full orthogonal action. -/
lemma negative_sigma (z : ℍ) (w : Fin 3 → ℝ) : negative (J • z) (sigma w)=negative z w := by
  have hx : (J • z).re= -z.re := by change ((J • z:ℍ):ℂ).re= -z.re;rw [coe_J_smul];rfl
  have hy : (J • z).im=z.im := by change ((J • z:ℍ):ℂ).im=z.im;rw [coe_J_smul];simp
  simp [negative_formula,sigma,hx,hy]

lemma negative_temperate (z : ℍ) : (negative z).HasTemperateGrowth := by
  have h0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 0).hasTemperateGrowth
  have h1 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 1).hasTemperateGrowth
  have h2 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).hasTemperateGrowth
  change (fun w => negative z w).HasTemperateGrowth
  simp_rw [negative_formula,div_eq_mul_inv]
  exact (((h1.add ((Function.HasTemperateGrowth.const (2*z.re)).mul h0)).sub
    ((Function.HasTemperateGrowth.const (z.re^2)).mul h2)).mul
    (Function.HasTemperateGrowth.const z.im⁻¹)).sub ((Function.HasTemperateGrowth.const z.im).mul h2)

/-- Genuine odd polynomial times the same original complex Gaussian, constructed as a Schwartz map. -/
def test (z τ : ℍ) : 𝓢((Fin 3 → ℝ),ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun w => (negative z w:ℂ)) (TernaryThetaSchwartz.gaussian z τ)

lemma test_apply (z τ : ℍ) (w : Fin 3 → ℝ) :
    test z τ w=(negative z w:ℂ)*scalarTerm z τ.re τ.im w := by
  have ht : (fun w => (negative z w:ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (negative_temperate z)
  rw [test,SchwartzMap.smulLeftCLM_apply_apply ht,TernaryThetaSchwartz.gaussian_apply]
  rfl

lemma scalar_neg (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    scalarTerm z u v (-w)=scalarTerm z u v w := by
  have hq : quadratic (-w)=quadratic w := by simp [quadratic]
  have hm : majorant z (-w)=majorant z w := by
    rw [majorant_coordinates,majorant_coordinates]
    simp only [Pi.neg_apply]
    ring
  simp only [scalarTerm,uFactor,vFactor,hq,hm]

lemma test_neg (z τ : ℍ) (w : Fin 3 → ℝ) : test z τ (-w)= -test z τ w := by
  simp only [test_apply,negative_neg,Complex.ofReal_neg,scalar_neg,neg_mul]

lemma test_invariant (g : SL(2,ℝ)) (z τ : ℍ) (w : Fin 3 → ℝ) :
    test (g • z) τ (conjugate g w)=test z τ w := by
  simp only [test_apply,negative_invariant,scalarTerm,uFactor,vFactor,
    quadratic_conjugate,TernaryThetaMajorant.invariant]

lemma test_sigma (z τ : ℍ) (w : Fin 3 → ℝ) : test (J • z) τ (sigma w)=test z τ w := by
  simp only [test_apply,negative_sigma,scalar_reflection]

/-- The genuine negative-determinant orthogonal conjugation has the required odd sign. -/
lemma test_disconnected (z τ : ℍ) (w : Fin 3 → ℝ) :
    test (J • z) τ (-sigma w)= -test z τ w := by
  rw [test_neg,test_sigma]

lemma test_base_ne_zero (τ : ℍ) : test TernaryThetaRealOverlap.base τ≠0 := by
  intro h
  have hv := congrArg (fun f : 𝓢((Fin 3 → ℝ),ℂ) => f ![0,1,-1]) h
  rw [test_apply] at hv
  have h2 : (![0,1,-1] : Fin 3 → ℝ) 2 = -1 := rfl
  have hn : negative TernaryThetaRealOverlap.base ![0,1,-1]=2 := by
    norm_num [negative_formula,TernaryThetaRealOverlap.base, h2]
  rw [hn] at hv
  simp only [_root_.zero_apply,scalarTerm] at hv
  exact (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hv

/-- The real-only odd modification still has componentwise source-evenness on the original cosets.
A parity-sensitive global test must therefore also change finite data. -/
lemma original_coset_reflection (N : ℕ) [NeZero N] (r : TernaryThetaDiscriminant.Residues N)
    (z τ : ℍ) :
    (∑'w : Fin 3 → ℤ,test (J • z) τ (TernaryThetaCosetKernel.point N r w))=
      ∑'w : Fin 3 → ℤ,test z τ (TernaryThetaCosetKernel.point N r w) := by
  rw [←(reindex N r).tsum_eq (fun w => test (J • z) τ (TernaryThetaCosetKernel.point N r w))]
  simp_rw [point_reindex,test_sigma]

end DirichletWeylBound.TernaryThetaOddSchwartz
