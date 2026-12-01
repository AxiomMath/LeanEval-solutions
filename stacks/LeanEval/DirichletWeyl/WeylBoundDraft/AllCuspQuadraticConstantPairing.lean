module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspComplexLogPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactReflectedLaplace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticConstantPairing
open Classical Complex MeasureTheory AllCuspLogPackets CompactSmoothL2Tests
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
include hχ

lemma logMean (i : SingularCusp χ) :
    AllCuspLogPairing.logMean χ (QuadraticConstantVector.oneVector q) i =ᵐ[volume]
      fun r=>(Real.exp (-r/2):ℂ) := by
  have he := CuspSliceAE.slice_ae (q:=q)
    (CuspidalZeroMode.measurable_representative χ _) measurable_const
    (QuadraticConstantVector.representative_one χ hχ) (RationalCuspAtlas.matrix i.val)
  filter_upwards [LogarithmicMeasure.quasi_exp.ae he] with r hr
  unfold AllCuspLogPairing.logMean
  have hm : HorizontalMeanPairing.mean (fun z=>CuspidalZeroMode.representative χ
      (QuadraticConstantVector.oneVector q) (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) • z))
      (Real.exp r)=1 := by
    unfold HorizontalMeanPairing.mean
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←integral_Ico_eq_integral_Ioc]
    calc
      _ = ∫ x in Set.Ico (0:ℝ) 1,(1:ℂ) := by
        apply integral_congr_ae
        filter_upwards [hr] with x hx
        change CuspidalZeroMode.representative χ (QuadraticConstantVector.oneVector q)
          (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) •
            UpperHalfPlane.ofComplex (⟨x,Real.exp r⟩:ℂ))=1 at hx
        rw [hx,map_one]
      _ = 1 := by simp
  rw [hm,mul_one]

lemma inner_packet (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    inner ℂ (QuadraticConstantVector.oneVector q) (AllCuspComplexLogPackets.packet χ i g)=
      CompactRealLaplace.transform g.val (1/2) := by
  rw [AllCuspComplexLogPackets.inner_packet,CompactRealLaplace.transform]
  apply integral_congr_ae
  filter_upwards [logMean χ hχ i] with r hr
  rw [hr,Complex.ofReal_exp]
  congr 1
  congr 1
  push_cast
  ring

lemma inner_synthesis (g : SingularCusp χ→space) :
    inner ℂ (QuadraticConstantVector.oneVector q) (AllCuspCompactSynthesis.synthesis χ g)=
      ∑ i,CompactRealLaplace.transform (g i).val (1/2) := by
  change inner ℂ _ (∑ i,AllCuspComplexLogPackets.packet χ i (AllCuspCompactSynthesis.test (g i)))=_
  simp only [inner_sum,inner_packet χ hχ]
  rfl

omit hχ in
lemma reflected_one (g h : ℝ→ℂ) : CompactReflectedLaplace.pair g h 1=
    CompactRealLaplace.transform h (1/2)*conj (CompactRealLaplace.transform g (1/2)) := by
  rw [CompactReflectedLaplace.pair,show (1:ℂ)-1/2=1/2 by ring,
    CompactReflectedLaplace.transform_conjugate]
  simp only [map_div₀,map_one,map_ofNat]

end DirichletWeylBound.AllCuspQuadraticConstantPairing
