module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeRamanujanSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinHeckeNormalization
open Complex FrickeRamanujanSeries
variable {q : ℕ}

lemma character_factor (χ : DirichletCharacter ℂ q) (a d : ℕ) :
    χ ((a*d:ℕ):ZMod q)*((χ⁻¹)^2) (d:ZMod q)=
      χ (a:ZMod q)*χ⁻¹ (d:ZMod q) := by
  rw [Nat.cast_mul,map_mul,MulChar.pow_apply' _ two_ne_zero,MulChar.inv_apply_eq_inv']
  by_cases hz : χ (d:ZMod q)=0
  · simp [hz]
  · field_simp

/-- Exact normalization of the no-Gauss cusp-zero divisor polynomial, including all bad indices. -/
theorem polynomial_eq (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    χ (n:ZMod q)*divisorPolynomial ((χ⁻¹)^2) (n:ℤ) (1+2*I*(t:ℂ))*(n:ℂ)^(I*(t:ℂ))=
      EisensteinHecke.coefficient q χ (-t) n := by
  rw [EisensteinHecke.coefficient_def]
  rw [Nat.sum_divisorsAntidiagonal' (fun a d =>
    χ (a:ZMod q)*χ⁻¹ (d:ZMod q)*(a:ℂ)^(-I*((-t:ℝ):ℂ))*(d:ℂ)^(I*((-t:ℝ):ℂ)))]
  simp only [divisorPolynomial,Int.natAbs_natCast,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hnd : (n/d)*d=n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hchar : χ (n:ZMod q)*((χ⁻¹)^2) (d:ZMod q)=
      χ ((n/d:ℕ):ZMod q)*χ⁻¹ (d:ZMod q) := by
    simpa only [hnd] using character_factor χ (n/d) d
  have hpow : (n:ℂ)^(I*(t:ℂ))=((n/d:ℕ):ℂ)^ (I*(t:ℂ))*(d:ℂ)^(I*(t:ℂ)) := by
    rw [← Complex.natCast_mul_natCast_cpow,← Nat.cast_mul,hnd]
  have hcombine : (d:ℂ)^(1-(1+2*I*(t:ℂ)))*(d:ℂ)^(I*(t:ℂ))=(d:ℂ)^(-I*(t:ℂ)) := by
    rw [← Complex.cpow_add _ _ hd0]
    congr 1
    ring
  simp only [Complex.ofReal_neg]
  rw [hpow]
  calc
    _ = (χ (n:ZMod q)*((χ⁻¹)^2) (d:ZMod q))*((n/d:ℕ):ℂ)^(I*(t:ℂ))*
        ((d:ℂ)^(1-(1+2*I*(t:ℂ)))*(d:ℂ)^(I*(t:ℂ))) := by ring
    _ = _ := by rw [hchar,hcombine];congr 2 <;> ring

end DirichletWeylBound.FrickeEisensteinHeckeNormalization
