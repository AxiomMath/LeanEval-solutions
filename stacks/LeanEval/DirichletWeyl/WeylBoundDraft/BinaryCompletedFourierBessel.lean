module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryDivisorMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryCompletedFourierBessel
open Classical Complex MeasureTheory Set
open BinaryThetaFourierCoefficients BinaryThetaDivisorCoefficients
variable (q : ℕ) [NeZero q]

lemma divisor_ne_zero {n c : ℤ} (hn : n≠0)
    (hc : c∈divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q))) : c≠0 := by
  have hd := (mem_divisors _ _ c).mp hc
  intro hz
  rw [hz,zero_dvd_iff] at hd
  exact (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)) hd

/-- The actual completed theta numerator has the conventional K-Bessel nonzero coefficient,
with the original exact finite signed-divisor functional. -/
lemma coefficient (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y : ℝ} (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>BinaryEpsteinContinuation.completed q A (point y hy x) s) n=
      (2*(q:ℂ)^s*(Real.sqrt y:ℂ)*(↑|n|:ℂ)^(s-1/2)*
        BesselK.K (s-1/2) (2*Real.pi*(↑|n|:ℝ)*y))*
          BoundaryDivisorCoefficient.value q (BinaryThetaPartialPoisson.coefficient q A) s n hn := by
  let K := BinaryThetaPartialPoisson.coefficient q A
  let D := divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q))
  have hc0 (c : ℤ) (hc : c∈D) : c≠0 := divisor_ne_zero q hn hc
  have hcd (c : ℤ) (hc : c∈D) : c∣n*(q:ℤ) := (mem_divisors _ _ c).mp hc
  rw [BinaryCompletedDivisorMellin.coefficient_completed q A hU hy hs hn]
  simp_rw [value_eq_sum q _ _ _ hn,Finset.mul_sum]
  rw [integral_finsetSum D (fun c hc=>BinaryDivisorMellin.integrable_term q K
    (by linarith : 1/2<s.re) hy (hc0 c hc) (hcd c hc))]
  unfold BoundaryDivisorCoefficient.value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [BinaryDivisorMellin.integral_term q K s hy hn (hc0 c hc) (hcd c hc)]
  have hnR : |(n:ℝ)|=(↑|n|:ℝ) := by norm_cast
  have hcC : ((|(c:ℝ)|:ℝ):ℂ)=(↑|c|:ℂ) := by norm_cast
  rw [hnR,hcC]
  simp only [Complex.ofReal_intCast]
  ring

end DirichletWeylBound.BinaryCompletedFourierBessel
