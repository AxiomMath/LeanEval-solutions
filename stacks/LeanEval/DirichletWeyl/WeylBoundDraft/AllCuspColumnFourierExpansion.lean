module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCompletedFourierContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalBoundaryLaws
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormalizedContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnFourierExpansion
open Classical Complex MeasureTheory Set AllCuspLogPackets AllCuspGlobalCoefficient
open AllCuspNormalizedContinuation CuspFourierPhase BinaryThetaFourierCoefficients
open scoped ComplexConjugate

lemma coefficient_conj (f : ℝ→ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>conj (f x)) n=conj (UnitIntervalFourier.coeff f (-n)) := by
  unfold UnitIntervalFourier.coeff
  rw [←integral_conj]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  simp only [map_mul,conj_phase,neg_neg]

lemma coefficient_div (f : ℝ→ℂ) (c : ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>f x/c) n=UnitIntervalFourier.coeff f n/c := by
  have he (x : ℝ) : f x/c=c⁻¹*f x := by ring
  simp_rw [he]
  rw [BinaryGaussianFourierMode.coefficient_const_mul]
  ring

lemma coefficient_sum {ι : Type*} (S : Finset ι) (f : ι→ℝ→ℂ)
    (hf : ∀i∈S,Continuous (f i)) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>∑i∈S,f i x) n=∑i∈S,UnitIntervalFourier.coeff (f i) n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum S (fun i hi=>(((CuspFourierPhase.smooth (-n)).continuous.mul
    (hf i hi)).integrableOn_Icc.mono_set Ico_subset_Icc_self))

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Original normalized physical column, with its complete primitive denominator and conjugation. -/
lemma column_sum (j : SingularCusp χ) (z : UpperHalfPlane) (s : ℂ) :
    column χ j z s=factor χ j s*conj (∑ψ : DirichletCharacter ℂ q,
      BinaryEpsteinContinuation.completed q (globalCoefficient χ j ψ) z (conj s)/
        BinaryPrimitiveContinuation.denominator q ψ (conj s)) := by
  unfold column AllCuspPrimitiveContinuation.global AllCuspPrimitiveContinuation.corrected
    AllCuspPrimitiveContinuation.row BinaryPrimitiveContinuation.continued
  change factor χ j s*conj (∑ψ : DirichletCharacter ℂ q,
    AllCuspBinaryEpstein.completed χ j j ψ ((RationalCuspAtlas.matrix j.val)⁻¹ • z) (conj s)/
      BinaryPrimitiveContinuation.denominator q ψ (conj s))=_
  simp_rw [←completed_global χ j]

/-- Actual nonzero physical column Fourier coefficient as its original finite projected numerators. -/
lemma coefficient_sum_formula (j : SingularCusp χ) {y : ℝ} (hy : 0<y) (s : ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>column χ j (point y hy x) s) n=
      factor χ j s*conj (∑ψ : DirichletCharacter ℂ q,
        UnitIntervalFourier.coeff (fun x=>BinaryEpsteinContinuation.completed q (globalCoefficient χ j ψ)
          (point y hy x) (conj s)) (-n)/BinaryPrimitiveContinuation.denominator q ψ (conj s)) := by
  simp_rw [column_sum χ j _ s]
  rw [BinaryGaussianFourierMode.coefficient_const_mul,coefficient_conj]
  congr 2
  rw [coefficient_sum Finset.univ _ (fun ψ _=>?_),Finset.sum_congr rfl (fun ψ _=>coefficient_div _ _ _)]
  have hc : Continuous (fun x=>BinaryEpsteinContinuation.completed q (globalCoefficient χ j ψ)
      (point y hy x) (conj s)) :=
    (BinaryEpsteinSpatial.continuous_spatial q (globalCoefficient χ j ψ) (conj s)).comp
      (BinaryThetaMellinFourier.continuous_point hy)
  exact hc.div_const _

end DirichletWeylBound.AllCuspColumnFourierExpansion
