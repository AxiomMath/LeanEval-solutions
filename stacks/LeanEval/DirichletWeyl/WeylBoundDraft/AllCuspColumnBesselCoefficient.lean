module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnFourierExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnBesselCoefficient
open Classical Complex MeasureTheory Set AllCuspLogPackets AllCuspGlobalCoefficient
open AllCuspNormalizedContinuation BinaryThetaFourierCoefficients
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine projected numerator arithmetic coefficient, before primitive normalization. -/
def numerator (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (hn : n≠0) : ℂ :=
  2*(q:ℂ)^s*(↑|n|:ℂ)^(s-1/2)*BoundaryDivisorCoefficient.value q
    (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) s n hn

/-- Literal physical column coefficient: original width, every projection, full denominator,
and the true conjugate parameter and negative Fourier mode. -/
def amplitude (j : SingularCusp χ) (s : ℂ) (n : ℤ) (hn : n≠0) : ℂ :=
  factor χ j s*conj (∑ψ : DirichletCharacter ℂ q,
    numerator χ j ψ (conj s) (-n) (neg_ne_zero.mpr hn)/
      BinaryPrimitiveContinuation.denominator q ψ (conj s))

lemma numerator_coefficient (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    {y : ℝ} (hy : 0<y) (s : ℂ) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>BinaryEpsteinContinuation.completed q (globalCoefficient χ j ψ)
      (point y hy x) s) n=OriginalPoincareBessel.profile (s-1/2) n y*numerator χ j ψ s n hn := by
  rw [BinaryCompletedFourierContinuation.coefficient q (globalCoefficient χ j ψ)
    (AllCuspGlobalBoundaryLaws.laws χ j ψ).1 hy s hn]
  unfold numerator OriginalPoincareBessel.profile
  have hnR : |(n:ℝ)|=(↑|n|:ℝ) := by norm_cast
  rw [hnR]
  rw [show BinaryThetaPartialPoisson.coefficient q (globalCoefficient χ j ψ)=
    (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) from rfl]
  ring

lemma conjugate_profile (s : ℂ) (n : ℤ) (y : ℝ) :
    conj (OriginalPoincareBessel.profile (conj s-1/2) (-n) y)=
      OriginalPoincareBessel.profile (s-1/2) n y := by
  unfold OriginalPoincareBessel.profile
  rw [map_mul,conj_ofReal,←BesselK.K_conj]
  have he : conj (conj s-(1/2:ℂ))=s-1/2 := by simp only [map_sub,map_div₀,conj_conj,map_one,map_ofNat]
  rw [he]
  simp only [Int.cast_neg,abs_neg]

/-- The literal original normalized physical column has this exact nonzero Bessel coefficient,
for every complex parameter. In particular no critical-line support or denominator premise is added. -/
lemma coefficient (j : SingularCusp χ) {y : ℝ} (hy : 0<y) (s : ℂ) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>column χ j (point y hy x) s) n=
      OriginalPoincareBessel.profile (s-1/2) n y*amplitude χ j s n hn := by
  rw [AllCuspColumnFourierExpansion.coefficient_sum_formula χ j hy s n]
  simp_rw [numerator_coefficient χ j _ hy (conj s) (neg_ne_zero.mpr hn),mul_div_assoc,
    ←Finset.mul_sum,map_mul,conjugate_profile]
  unfold amplitude
  ring

end DirichletWeylBound.AllCuspColumnBesselCoefficient
