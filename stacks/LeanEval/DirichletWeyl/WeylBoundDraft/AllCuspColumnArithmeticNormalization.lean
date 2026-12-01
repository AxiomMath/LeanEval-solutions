module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnBesselCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnArithmeticNormalization
open Classical Complex AllCuspLogPackets AllCuspGlobalCoefficient
open AllCuspNormalizedContinuation AllCuspColumnBesselCoefficient AllCuspCellCode
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Every original primitive projection, with its genuine Dirichlet denominator. -/
def arithmeticSum (j : SingularCusp χ) (s : ℂ) (n : ℤ) (hn : n≠0) : ℂ :=
  ∑ψ : DirichletCharacter ℂ q, BoundaryDivisorCoefficient.value q
    (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) s n hn /
      ψ.LFunction (2*s)

/-- The exact width and archimedean factor after cancelling the primitive q-power. -/
def prefactor (j : SingularCusp χ) (s : ℂ) (n : ℤ) : ℂ :=
  (width χ j:ℂ)/(q:ℂ)*(width χ j:ℂ)^(-s)*(Real.pi:ℂ)^s*(↑|n|:ℂ)^(s-1/2)/Gamma s

lemma numerator_div_denominator (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    numerator χ j ψ s n hn/BinaryPrimitiveContinuation.denominator q ψ s=
      (2*(Real.pi:ℂ)^s*(↑|n|:ℂ)^(s-1/2)/Gamma s)*
        (BoundaryDivisorCoefficient.value q
          (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c])
          s n hn/ψ.LFunction (2*s)) := by
  unfold numerator BinaryPrimitiveContinuation.denominator
  calc
    _=((2*(↑|n|:ℂ)^(s-1/2)*BoundaryDivisorCoefficient.value q
        (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c])
        s n hn)*(q:ℂ)^s)/(((Real.pi:ℂ)^(-s)*Gamma s*ψ.LFunction (2*s))*(q:ℂ)^s) := by ring
    _=(2*(↑|n|:ℂ)^(s-1/2)*BoundaryDivisorCoefficient.value q
        (fun c d=>BinaryEpsteinGCDCoefficient.ringCoefficient q (globalCoefficient χ j ψ) ![d,c])
        s n hn)/((Real.pi:ℂ)^(-s)*Gamma s*ψ.LFunction (2*s)) :=
      mul_div_mul_right _ _ (BinaryPrimitiveContinuation.q_cpow_ne_zero q s)
    _=_ := by rw [Complex.cpow_neg];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

lemma conj_positive_cpow {a : ℝ} (ha : 0≤a) (s : ℂ) :
    conj ((a:ℂ)^(conj s))=(a:ℂ)^s := by
  simpa only [conj_ofReal,conj_conj] using
    (Complex.conj_cpow (a:ℂ) s
      (by rw [Complex.arg_ofReal_of_nonneg ha];exact Real.pi_ne_zero.symm)).symm

lemma conj_mode_power (s : ℂ) (n : ℤ) :
    conj ((↑|-n|:ℂ)^(conj s-1/2))=(↑|n|:ℂ)^(s-1/2) := by
  rw [abs_neg]
  have he : conj s-1/2=conj (s-1/2) := by simp only [map_sub,map_div₀,map_one,map_ofNat]
  rw [he]
  exact_mod_cast conj_positive_cpow (Int.cast_nonneg (R:=ℝ) (abs_nonneg n)) (s-1/2)

/-- Exact arithmetic formula for the original physical amplitude, at every complex parameter.
All divisions remain totalized; no nonvanishing or character restriction is introduced. -/
lemma amplitude_eq (j : SingularCusp χ) (s : ℂ) (n : ℤ) (hn : n≠0) :
    amplitude χ j s n hn=prefactor χ j s n*
      conj (arithmeticSum χ j (conj s) (-n) (neg_ne_zero.mpr hn)) := by
  unfold amplitude
  simp_rw [numerator_div_denominator,←Finset.mul_sum]
  change factor χ j s*conj ((2*(Real.pi:ℂ)^(conj s)*(↑|-n|:ℂ)^(conj s-1/2)/Gamma (conj s))*
    arithmeticSum χ j (conj s) (-n) (neg_ne_zero.mpr hn))=_
  rw [map_mul,map_div₀,map_mul,map_mul,map_ofNat,
    conj_positive_cpow Real.pi_pos.le,conj_mode_power,Complex.Gamma_conj,conj_conj]
  unfold factor prefactor
  simp only [div_eq_mul_inv,mul_inv_rev]
  norm_num
  ring

lemma conjugate_amplitude (j : SingularCusp χ) (s : ℂ) (n : ℤ) (hn : n≠0) :
    conj (amplitude χ j s n hn)=conj (prefactor χ j s n)*
      arithmeticSum χ j (conj s) (-n) (neg_ne_zero.mpr hn) := by
  rw [amplitude_eq,map_mul,conj_conj]

end DirichletWeylBound.AllCuspColumnArithmeticNormalization
