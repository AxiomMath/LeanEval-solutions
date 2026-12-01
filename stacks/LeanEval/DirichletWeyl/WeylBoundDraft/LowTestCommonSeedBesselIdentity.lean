module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCommonSeedBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusBesselTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowTestCommonSeedBesselIdentity
open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The actual noncompact lowTest seeds satisfy the literal U/J identity, with no additional premise. -/
theorem original (T U : ℝ) (hT : 0<T) (hU : 0<U) {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLLowTest.seed T) (OriginalKLLowTest.seed U) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLLowTest.seed T)*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLLowTest.seed U)) := by
  have heT := (OriginalKLLowTest.isometry T hT).1
  have heU := (OriginalKLLowTest.isometry U hU).1
  rw [OriginalKLLowTest.seed_eq T hT] at heT ⊢
  rw [OriginalKLLowTest.seed_eq U hU] at heU ⊢
  exact SchwartzCommonSeedBesselIdentity.value _ _ heT heU hX

/-- Exact actual packet consumer, retaining the independent mixed parameters. -/
theorem packets (T U : ℝ) (hT : 0<T) (hU : 0<U) {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLLowTest.seed T) (OriginalKLLowTest.seed U) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        LowTestSquareRootPacket.packet T (t:ℂ)*conj (LowTestSquareRootPacket.packet U (t:ℂ)) := by
  simpa only [OriginalKLLowTest.transform T hT,OriginalKLLowTest.transform U hU] using original T U hT hU hX

lemma integrable (T U : ℝ) (hT : 0<T) (hU : 0<U) {x : ℝ} (hx : 0<x) :
    Integrable (fun t : ℝ => (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*
      LowTestSquareRootPacket.packet T (t:ℂ)*conj (LowTestSquareRootPacket.packet U (t:ℂ))) := by
  have heT := (OriginalKLLowTest.isometry T hT).1
  have heU := (OriginalKLLowTest.isometry U hU).1
  rw [OriginalKLLowTest.seed_eq T hT] at heT
  rw [OriginalKLLowTest.seed_eq U hU] at heU
  have hi := SchwartzCommonSeedBesselIdentity.integrable _ _ heT heU hx
  simpa only [←OriginalKLLowTest.seed_eq T hT,←OriginalKLLowTest.seed_eq U hU,
    OriginalKLLowTest.transform T hT,OriginalKLLowTest.transform U hU] using hi

lemma packet_product (T t : ℝ) :
    LowTestSquareRootPacket.packet T (t:ℂ)*conj (LowTestSquareRootPacket.packet T (t:ℂ))=
      SpectralTest.lowTest T (t:ℂ)/(Real.cosh (Real.pi*t):ℂ) := by
  have he := LowTestSquareRootPacket.normalization T t
  have hr : ((SpectralTest.lowTest T (t:ℂ)).re:ℂ)=SpectralTest.lowTest T (t:ℂ) := by
    rw [SpectralTest.lowTest_real]
    rfl
  rw [Complex.mul_conj']
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mpr
  rw [←ofReal_pow,←ofReal_mul,←hr]
  exact congrArg Complex.ofReal (by nlinarith [he])

/-- Exact identification with the previously defined Annals plus Bessel transform. -/
theorem plus_transform (T : ℝ) (hT : 0<T) {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLLowTest.seed T) (OriginalKLLowTest.seed T) X=
      ((X:ℂ)/(Real.pi:ℂ))*PlusBesselTransform.transform
        (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)) (4*Real.pi*X) := by
  rw [packets T T hT hT hX,PlusBesselTransform.transform]
  have he (t : ℝ) : (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
      LowTestSquareRootPacket.packet T (t:ℂ)*conj (LowTestSquareRootPacket.packet T (t:ℂ))=
      PlusBesselTransform.kernel (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)) (4*Real.pi*X) t := by
    rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),packet_product]
    unfold PlusBesselTransform.kernel
    ring
  simp_rw [he]
  ring

end DirichletWeylBound.LowTestCommonSeedBesselIdentity
